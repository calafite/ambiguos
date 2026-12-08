#include "amb_rts.h"

#include <stdio.h>
#include <math.h>
#include <stdlib.h>

#if !defined(__GNUC__) && !defined(__clang__)
#error "amb_rts.c needs __builtin_*_overflow (GCC or clang) for checked integer arithmetic"
#endif

static uint64_t total_allocs = 0;
static uint64_t total_frees = 0;
static uint64_t reuse_hits = 0;
static uint64_t reuse_misses = 0;

static void amb_fatal(const char *message) {
    fprintf(stderr, "amb_rts: %s\n", message);
    abort();
}

static AmbObj *amb_object(AmbVal value) {
    return (AmbObj *)value;
}

static void *amb_allocate(size_t prefix, size_t count, size_t element) {
    if (element != 0 && count > (SIZE_MAX - prefix) / element) {
        amb_fatal("allocation size overflow");
    }
    void *memory = calloc(1, prefix + count * element);
    if (memory == NULL) {
        amb_fatal("out of memory");
    }
    total_allocs++;
    return memory;
}

AmbVal amb_alloc_con(uint16_t tag, uint8_t num_fields) {
    if (num_fields == 0) {
        return amb_nullary(tag);
    }
    AmbCon *con = amb_allocate(offsetof(AmbCon, fields), num_fields, sizeof(AmbVal));
    con->hdr.rc = 1;
    con->hdr.tag = tag;
    con->hdr.kind = AMB_KIND_CON;
    con->hdr.num_ptrs = num_fields;
    return (AmbVal)con;
}

AmbVal amb_alloc_pap(void *fn_fast, AmbSlowFn fn_clos, uint16_t arity, uint16_t n_args, const AmbVal *args) {
    if (fn_clos == NULL) {
        amb_fatal("partial application without a slow entry");
    }
    if (n_args >= arity) {
        amb_fatal("partial application must capture fewer arguments than its arity");
    }
    if (n_args > 0 && args == NULL) {
        amb_fatal("partial application captures a null argument array");
    }
    AmbPap *pap = amb_allocate(offsetof(AmbPap, args), n_args, sizeof(AmbVal));
    pap->hdr.rc = 1;
    pap->hdr.tag = 0;
    pap->hdr.kind = AMB_KIND_PAP;
    pap->hdr.num_ptrs = n_args > 255 ? 255 : (uint8_t)n_args;
    pap->fn_clos = fn_clos;
    pap->fn_fast = fn_fast;
    pap->arity = arity;
    pap->n_args = n_args;
    for (uint16_t index = 0; index < n_args; index++) {
        pap->args[index] = args[index];
    }
    return (AmbVal)pap;
}

void amb_inc(AmbVal value) {
    if (!amb_is_heap(value)) {
        return;
    }
    AmbObj *object = amb_object(value);
    if (object->rc == AMB_IMMORTAL_RC) {
        return;
    }
#ifdef AMB_DEBUG
    if (object->rc == AMB_IMMORTAL_RC - 1) {
        amb_fatal("reference count overflow");
    }
    if (object->rc == 0) {
        amb_fatal("increment of a freed object");
    }
#endif
    object->rc++;
}

void amb_dec(AmbVal value) {
    if (!amb_is_heap(value)) {
        return;
    }
    AmbObj *object = amb_object(value);
    if (object->rc == AMB_IMMORTAL_RC) {
        return;
    }
    if (object->rc == 0) {
#ifdef AMB_DEBUG
        amb_fatal("decrement of a freed object");
#endif
        return;
    }
    object->rc--;
    if (object->rc == 0) {
        amb_free_slow(object);
    }
}

void amb_free_slow(AmbObj *object) {
    size_t size = 0;
    switch (object->kind) {
    case AMB_KIND_CON:
    case AMB_KIND_REUSE: {
        AmbCon *con = (AmbCon *)object;
        for (uint8_t index = 0; index < con->hdr.num_ptrs; index++) {
            amb_dec(con->fields[index]);
        }
        size = offsetof(AmbCon, fields) + (size_t)con->hdr.num_ptrs * sizeof(AmbVal);
        break;
    }
    case AMB_KIND_PAP: {
        AmbPap *pap = (AmbPap *)object;
        for (uint16_t index = 0; index < pap->n_args; index++) {
            amb_dec(pap->args[index]);
        }
        size = offsetof(AmbPap, args) + (size_t)pap->n_args * sizeof(AmbVal);
        break;
    }
    case AMB_KIND_FLOAT:
        size = sizeof(AmbFloat);
        break;
    case AMB_KIND_STRING: {
        AmbString *string = (AmbString *)object;
        if (string->owner != NULL) {
            size = sizeof(AmbString);
            amb_dec((AmbVal)string->owner);
        } else {
            size = sizeof(AmbString) + (size_t)string->byte_len + 1;
        }
        break;
    }
    default:
        amb_fatal("freeing an object kind that has no layout yet");
    }
#ifdef AMB_DEBUG
    memset(object, 0xdd, size);
#else
    (void)size;
#endif
    free(object);
    total_frees++;
}

AmbVal amb_apply1(AmbVal function, AmbVal argument) {
    if (!amb_is_heap(function)) {
        amb_fatal("application of a non-heap value");
    }
    AmbObj *object = amb_object(function);
    if (object->kind != AMB_KIND_PAP) {
        amb_fatal("application of a non-function object");
    }
    AmbPap *pap = (AmbPap *)object;
    if (pap->fn_clos == NULL) {
        amb_fatal("application of a function without a slow entry");
    }
    return pap->fn_clos(pap, argument);
}

static const AmbPap *amb_pap_checked(const AmbPap *pap) {
    if (pap == NULL) {
        amb_fatal("partial application access on null");
    }
    if (pap->hdr.kind != AMB_KIND_PAP) {
        amb_fatal("partial application access on a non-PAP object");
    }
    return pap;
}

uint16_t amb_pap_count(const AmbPap *pap) {
    return amb_pap_checked(pap)->n_args;
}

AmbVal amb_pap_arg(const AmbPap *pap, uint16_t index) {
    if (index >= amb_pap_checked(pap)->n_args) {
        amb_fatal("partial application argument index out of range");
    }
    return pap->args[index];
}

AmbVal amb_pap_extend(AmbPap *pap, AmbVal argument) {
    amb_pap_checked(pap);
    if ((uint32_t)pap->n_args + 1 >= pap->arity) {
        amb_fatal("partial application extension would saturate the function");
    }
    uint16_t count = (uint16_t)(pap->n_args + 1);
    AmbVal *captures = malloc((size_t)count * sizeof(AmbVal));
    if (captures == NULL) {
        amb_fatal("out of memory");
    }
    for (uint16_t index = 0; index < pap->n_args; index++) {
        captures[index] = pap->args[index];
        amb_inc(captures[index]);
    }
    captures[pap->n_args] = argument;
    AmbVal extended = amb_alloc_pap(pap->fn_fast, pap->fn_clos, pap->arity, count, captures);
    free(captures);
    return extended;
}

uint64_t amb_live_objects(void) {
    return total_allocs - total_frees;
}

uint64_t amb_total_allocs(void) {
    return total_allocs;
}

uint64_t amb_total_frees(void) {
    return total_frees;
}

static uint32_t amb_decode_utf8(const char *bytes, uint64_t remaining, uint64_t *consumed) {
    const unsigned char *p = (const unsigned char *)bytes;
    unsigned char first = p[0];
    uint32_t code_point;
    uint64_t need;
    uint32_t minimum;
    if (first < 0x80) {
        *consumed = 1;
        return first;
    }
    if ((first & 0xE0) == 0xC0) {
        need = 2;
        code_point = first & 0x1Fu;
        minimum = 0x80;
    } else if ((first & 0xF0) == 0xE0) {
        need = 3;
        code_point = first & 0x0Fu;
        minimum = 0x800;
    } else if ((first & 0xF8) == 0xF0) {
        need = 4;
        code_point = first & 0x07u;
        minimum = 0x10000;
    } else {
        *consumed = 1;
        return 0xFFFD;
    }
    if (remaining < need) {
        *consumed = 1;
        return 0xFFFD;
    }
    for (uint64_t index = 1; index < need; index++) {
        if ((p[index] & 0xC0) != 0x80) {
            *consumed = 1;
            return 0xFFFD;
        }
        code_point = (code_point << 6) | (p[index] & 0x3Fu);
    }
    if (code_point < minimum || code_point > 0x10FFFF || (code_point >= 0xD800 && code_point <= 0xDFFF)) {
        *consumed = 1;
        return 0xFFFD;
    }
    *consumed = need;
    return code_point;
}

uint16_t amb_value_tag(AmbVal value) {
    if (amb_is_immediate(value) && (value & 0xffu) == 0x02u) {
        return amb_nullary_tag(value);
    }
    if (amb_is_heap(value) && (amb_object(value)->kind == AMB_KIND_CON || amb_object(value)->kind == AMB_KIND_STRING)) {
        return amb_object(value)->tag;
    }
    amb_fatal("value has no constructor tag");
    return 0;
}

static AmbCon *amb_con_checked(AmbVal value, uint8_t index) {
    if (!amb_is_heap(value) || amb_object(value)->kind != AMB_KIND_CON) {
        amb_fatal("constructor access on a non-constructor value");
    }
    AmbCon *con = (AmbCon *)value;
    if (index >= con->hdr.num_ptrs) {
        amb_fatal("constructor field index out of range");
    }
    return con;
}

AmbVal amb_con_get(AmbVal value, uint8_t index) {
    if (amb_is_heap(value) && amb_object(value)->kind == AMB_KIND_STRING) {
        const AmbString *string = (const AmbString *)value;
        if (string->hdr.tag != 1 || index > 1) {
            amb_fatal("string field access out of range");
        }
        if (index == 0) {
            uint64_t consumed;
            return amb_char(amb_decode_utf8(string->data, string->byte_len, &consumed));
        }
        return amb_string_slice(value, amb_fixnum(1));
    }
    AmbVal field = amb_con_checked(value, index)->fields[index];
    amb_inc(field);
    return field;
}

void amb_con_set(AmbVal value, uint8_t index, AmbVal field) {
    amb_con_checked(value, index)->fields[index] = field;
}

AmbVal amb_bool(bool value) {
    return amb_nullary(value ? 1 : 0);
}

static int64_t amb_fixnum_operand(AmbVal value) {
    if (!amb_is_fixnum(value)) {
        amb_fatal("big integer support is not implemented");
    }
    return amb_unfixnum(value);
}

static AmbVal amb_fixnum_result(int64_t number) {
    if (number < AMB_FIXNUM_MIN || number > AMB_FIXNUM_MAX) {
        amb_fatal("big integer support is not implemented");
    }
    return amb_fixnum(number);
}

AmbVal amb_int_add(AmbVal left, AmbVal right) {
    int64_t result;
    if (__builtin_add_overflow(amb_fixnum_operand(left), amb_fixnum_operand(right), &result)) {
        amb_fatal("big integer support is not implemented");
    }
    return amb_fixnum_result(result);
}

AmbVal amb_int_sub(AmbVal left, AmbVal right) {
    int64_t result;
    if (__builtin_sub_overflow(amb_fixnum_operand(left), amb_fixnum_operand(right), &result)) {
        amb_fatal("big integer support is not implemented");
    }
    return amb_fixnum_result(result);
}

static int64_t amb_checked_mul(int64_t left, int64_t right) {
    int64_t result;
    if (__builtin_mul_overflow(left, right, &result) || result < AMB_FIXNUM_MIN || result > AMB_FIXNUM_MAX) {
        amb_fatal("big integer support is not implemented");
    }
    return result;
}

AmbVal amb_int_mul(AmbVal left, AmbVal right) {
    return amb_fixnum(amb_checked_mul(amb_fixnum_operand(left), amb_fixnum_operand(right)));
}

AmbVal amb_int_neg(AmbVal value) {
    int64_t result;
    if (__builtin_sub_overflow((int64_t)0, amb_fixnum_operand(value), &result)) {
        amb_fatal("big integer support is not implemented");
    }
    return amb_fixnum_result(result);
}

/* Fixnums fit in 63 bits, so the C operators below never overflow int64. */
AmbVal amb_int_div(AmbVal left, AmbVal right) {
    int64_t dividend = amb_fixnum_operand(left);
    int64_t divisor = amb_fixnum_operand(right);
    if (divisor == 0) {
        return amb_fixnum(0);
    }
    int64_t quotient = dividend / divisor;
    int64_t remainder = dividend % divisor;
    if (remainder != 0 && ((remainder < 0) != (divisor < 0))) {
        quotient -= 1;
    }
    return amb_fixnum_result(quotient);
}

AmbVal amb_int_mod(AmbVal left, AmbVal right) {
    int64_t dividend = amb_fixnum_operand(left);
    int64_t divisor = amb_fixnum_operand(right);
    if (divisor == 0) {
        return amb_fixnum(0);
    }
    int64_t remainder = dividend % divisor;
    if (remainder != 0 && ((remainder < 0) != (divisor < 0))) {
        remainder += divisor;
    }
    return amb_fixnum_result(remainder);
}

AmbVal amb_int_pow(AmbVal base, AmbVal exponent) {
    int64_t factor = amb_fixnum_operand(base);
    int64_t remaining = amb_fixnum_operand(exponent);
    if (remaining < 0) {
        return amb_fixnum(0);
    }
    int64_t result = 1;
    while (remaining > 0) {
        if ((remaining & 1) != 0) {
            result = amb_checked_mul(result, factor);
        }
        remaining >>= 1;
        if (remaining > 0) {
            factor = amb_checked_mul(factor, factor);
        }
    }
    return amb_fixnum(result);
}

AmbVal amb_int_eq(AmbVal left, AmbVal right) {
    return amb_bool(amb_fixnum_operand(left) == amb_fixnum_operand(right));
}

AmbVal amb_int_ne(AmbVal left, AmbVal right) {
    return amb_bool(amb_fixnum_operand(left) != amb_fixnum_operand(right));
}

AmbVal amb_int_lt(AmbVal left, AmbVal right) {
    return amb_bool(amb_fixnum_operand(left) < amb_fixnum_operand(right));
}

AmbVal amb_int_le(AmbVal left, AmbVal right) {
    return amb_bool(amb_fixnum_operand(left) <= amb_fixnum_operand(right));
}

AmbVal amb_int_gt(AmbVal left, AmbVal right) {
    return amb_bool(amb_fixnum_operand(left) > amb_fixnum_operand(right));
}

AmbVal amb_int_ge(AmbVal left, AmbVal right) {
    return amb_bool(amb_fixnum_operand(left) >= amb_fixnum_operand(right));
}

AmbVal amb_float_new(double value) {
    AmbFloat *box = amb_allocate(sizeof(AmbFloat), 0, 0);
    box->hdr.rc = 1;
    box->hdr.tag = 0;
    box->hdr.kind = AMB_KIND_FLOAT;
    box->hdr.num_ptrs = 0;
    box->value = value;
    return (AmbVal)box;
}

double amb_float_value(AmbVal value) {
    if (!amb_is_heap(value) || amb_object(value)->kind != AMB_KIND_FLOAT) {
        amb_fatal("expected a float");
    }
    return ((AmbFloat *)value)->value;
}

AmbVal amb_float_add(AmbVal left, AmbVal right) {
    return amb_float_new(amb_float_value(left) + amb_float_value(right));
}

AmbVal amb_float_sub(AmbVal left, AmbVal right) {
    return amb_float_new(amb_float_value(left) - amb_float_value(right));
}

AmbVal amb_float_mul(AmbVal left, AmbVal right) {
    return amb_float_new(amb_float_value(left) * amb_float_value(right));
}

AmbVal amb_float_div(AmbVal left, AmbVal right) {
    return amb_float_new(amb_float_value(left) / amb_float_value(right));
}

AmbVal amb_float_neg(AmbVal value) {
    return amb_float_new(-amb_float_value(value));
}

AmbVal amb_float_eq(AmbVal left, AmbVal right) {
    return amb_bool(amb_float_value(left) == amb_float_value(right));
}

AmbVal amb_float_lt(AmbVal left, AmbVal right) {
    return amb_bool(amb_float_value(left) < amb_float_value(right));
}

AmbVal amb_float_le(AmbVal left, AmbVal right) {
    return amb_bool(amb_float_value(left) <= amb_float_value(right));
}

AmbVal amb_float_gt(AmbVal left, AmbVal right) {
    return amb_bool(amb_float_value(left) > amb_float_value(right));
}

AmbVal amb_float_ge(AmbVal left, AmbVal right) {
    return amb_bool(amb_float_value(left) >= amb_float_value(right));
}

AmbVal amb_float_sqrt(AmbVal value) {
    return amb_float_new(sqrt(amb_float_value(value)));
}

AmbVal amb_float_sin(AmbVal value) {
    return amb_float_new(sin(amb_float_value(value)));
}

AmbVal amb_float_cos(AmbVal value) {
    return amb_float_new(cos(amb_float_value(value)));
}

AmbVal amb_float_exp(AmbVal value) {
    return amb_float_new(exp(amb_float_value(value)));
}

AmbVal amb_float_log(AmbVal value) {
    return amb_float_new(log(amb_float_value(value)));
}

AmbVal amb_int_to_float(AmbVal value) {
    return amb_float_new((double)amb_fixnum_operand(value));
}

static AmbVal amb_float_to_fixnum(double integral) {
    if (!isfinite(integral)) {
        return amb_fixnum(0);
    }
    if (integral < -4611686018427387904.0 || integral >= 4611686018427387904.0) {
        amb_fatal("big integer support is not implemented");
    }
    return amb_fixnum((int64_t)integral);
}

AmbVal amb_float_to_int(AmbVal value) {
    double number = amb_float_value(value);
    return amb_float_to_fixnum(isfinite(number) ? nearbyint(number) : number);
}

AmbVal amb_float_truncate(AmbVal value) {
    double number = amb_float_value(value);
    return amb_float_to_fixnum(isfinite(number) ? trunc(number) : number);
}

/* ---- strings ---- */

typedef struct {
    char *data;
    uint64_t length;
    uint64_t capacity;
} AmbBuffer;

static void amb_buffer_push(AmbBuffer *buffer, const char *bytes, uint64_t count) {
    if (count > UINT64_MAX - buffer->length - 16 || buffer->length + count + 16 > SIZE_MAX / 2) {
        amb_fatal("string size overflow");
    }
    if (buffer->length + count > buffer->capacity) {
        uint64_t capacity = buffer->capacity * 2 > buffer->length + count + 16 ? buffer->capacity * 2 : buffer->length + count + 16;
        char *grown = realloc(buffer->data, (size_t)capacity);
        if (grown == NULL) {
            amb_fatal("out of memory");
        }
        buffer->data = grown;
        buffer->capacity = capacity;
    }
    if (count > 0) {
        memcpy(buffer->data + buffer->length, bytes, (size_t)count);
    }
    buffer->length += count;
}

static uint64_t amb_encode_utf8(uint32_t code_point, char out[4]) {
    if (code_point > 0x10FFFF || (code_point >= 0xD800 && code_point <= 0xDFFF)) {
        code_point = 0xFFFD;
    }
    if (code_point < 0x80) {
        out[0] = (char)code_point;
        return 1;
    }
    if (code_point < 0x800) {
        out[0] = (char)(0xC0 | (code_point >> 6));
        out[1] = (char)(0x80 | (code_point & 0x3F));
        return 2;
    }
    if (code_point < 0x10000) {
        out[0] = (char)(0xE0 | (code_point >> 12));
        out[1] = (char)(0x80 | ((code_point >> 6) & 0x3F));
        out[2] = (char)(0x80 | (code_point & 0x3F));
        return 3;
    }
    out[0] = (char)(0xF0 | (code_point >> 18));
    out[1] = (char)(0x80 | ((code_point >> 12) & 0x3F));
    out[2] = (char)(0x80 | ((code_point >> 6) & 0x3F));
    out[3] = (char)(0x80 | (code_point & 0x3F));
    return 4;
}

static uint64_t amb_count_chars(const char *bytes, uint64_t length) {
    uint64_t count = 0;
    uint64_t offset = 0;
    while (offset < length) {
        uint64_t consumed;
        amb_decode_utf8(bytes + offset, length - offset, &consumed);
        offset += consumed;
        count++;
    }
    return count;
}

static bool amb_is_nil(AmbVal value) {
    return amb_is_immediate(value) && (value & 0xffu) == 0x02u && amb_nullary_tag(value) == 0;
}

static bool amb_is_string_object(AmbVal value) {
    return amb_is_heap(value) && amb_object(value)->kind == AMB_KIND_STRING;
}

AmbVal amb_string_new(const char *utf8, uint64_t byte_len) {
    if (byte_len == 0) {
        return amb_nullary(0);
    }
    if (utf8 == NULL) {
        amb_fatal("string from a null buffer");
    }
    if (byte_len > SIZE_MAX / 2) {
        amb_fatal("string size overflow");
    }
    AmbString *string = amb_allocate(sizeof(AmbString), (size_t)byte_len + 1, 1);
    char *storage = (char *)string + sizeof(AmbString);
    memcpy(storage, utf8, (size_t)byte_len);
    storage[byte_len] = '\0';
    string->hdr.rc = 1;
    string->hdr.tag = 1;
    string->hdr.kind = AMB_KIND_STRING;
    string->hdr.num_ptrs = 0;
    string->byte_len = byte_len;
    string->char_len = amb_count_chars(storage, byte_len);
    string->data = storage;
    string->owner = NULL;
    return (AmbVal)string;
}

/* Appends the bytes of a string or of a Nil/Cons list of characters. */
static void amb_collect_text(AmbVal value, AmbBuffer *buffer) {
    for (;;) {
        if (amb_is_nil(value)) {
            return;
        }
        if (amb_is_string_object(value)) {
            const AmbString *string = (const AmbString *)value;
            amb_buffer_push(buffer, string->data, string->byte_len);
            return;
        }
        if (amb_is_heap(value) && amb_object(value)->kind == AMB_KIND_CON && amb_object(value)->tag == 1 && amb_object(value)->num_ptrs == 2) {
            AmbCon *cell = (AmbCon *)value;
            AmbVal head = cell->fields[0];
            if (!amb_is_immediate(head) || (head & 0xffu) != 0x06u) {
                amb_fatal("list of characters contains a non-character");
            }
            char encoded[4];
            uint64_t count = amb_encode_utf8(amb_char_codepoint(head), encoded);
            amb_buffer_push(buffer, encoded, count);
            value = cell->fields[1];
            continue;
        }
        amb_fatal("expected a string or a list of characters");
    }
}

typedef struct {
    AmbVal value;
    bool owned;
} AmbText;

static AmbText amb_text_view(AmbVal value) {
    AmbText view;
    view.owned = false;
    view.value = value;
    if (amb_is_nil(value) || amb_is_string_object(value)) {
        return view;
    }
    AmbBuffer buffer = {NULL, 0, 0};
    amb_collect_text(value, &buffer);
    view.value = amb_string_new(buffer.data, buffer.length);
    view.owned = true;
    free(buffer.data);
    return view;
}

static void amb_text_release(AmbText view) {
    if (view.owned) {
        amb_dec(view.value);
    }
}

static const AmbString *amb_text_string(AmbText view) {
    return amb_is_nil(view.value) ? NULL : (const AmbString *)view.value;
}

static const char *amb_text_data(const AmbString *string) {
    return string == NULL ? "" : string->data;
}

static uint64_t amb_text_bytes(const AmbString *string) {
    return string == NULL ? 0 : string->byte_len;
}

static uint64_t amb_text_chars(const AmbString *string) {
    return string == NULL ? 0 : string->char_len;
}

const char *amb_string_data(AmbVal value) {
    if (amb_is_nil(value)) {
        return "";
    }
    if (!amb_is_string_object(value)) {
        amb_fatal("expected a packed string");
    }
    return ((const AmbString *)value)->data;
}

uint64_t amb_string_byte_len(AmbVal value) {
    if (amb_is_nil(value)) {
        return 0;
    }
    if (!amb_is_string_object(value)) {
        amb_fatal("expected a packed string");
    }
    return ((const AmbString *)value)->byte_len;
}

AmbVal amb_string_append(AmbVal left, AmbVal right) {
    AmbText a = amb_text_view(left);
    AmbText b = amb_text_view(right);
    const AmbString *sa = amb_text_string(a);
    const AmbString *sb = amb_text_string(b);
    AmbBuffer buffer = {NULL, 0, 0};
    amb_buffer_push(&buffer, amb_text_data(sa), amb_text_bytes(sa));
    amb_buffer_push(&buffer, amb_text_data(sb), amb_text_bytes(sb));
    AmbVal result = amb_string_new(buffer.data, buffer.length);
    free(buffer.data);
    amb_text_release(a);
    amb_text_release(b);
    return result;
}

AmbVal amb_string_length(AmbVal value) {
    AmbText view = amb_text_view(value);
    uint64_t length = amb_text_chars(amb_text_string(view));
    amb_text_release(view);
    return amb_fixnum_result((int64_t)length);
}

AmbVal amb_string_eq(AmbVal left, AmbVal right) {
    AmbText a = amb_text_view(left);
    AmbText b = amb_text_view(right);
    const AmbString *sa = amb_text_string(a);
    const AmbString *sb = amb_text_string(b);
    bool equal = amb_text_bytes(sa) == amb_text_bytes(sb) && (amb_text_bytes(sa) == 0 || memcmp(sa->data, sb->data, (size_t)sa->byte_len) == 0);
    amb_text_release(a);
    amb_text_release(b);
    return amb_bool(equal);
}

/* Byte offset of the character at the given index (index <= char count). */
static uint64_t amb_char_offset(const AmbString *string, uint64_t index) {
    uint64_t offset = 0;
    for (uint64_t seen = 0; seen < index; seen++) {
        uint64_t consumed;
        amb_decode_utf8(string->data + offset, string->byte_len - offset, &consumed);
        offset += consumed;
    }
    return offset;
}

AmbVal amb_string_index(AmbVal value, AmbVal index) {
    int64_t position = amb_fixnum_operand(index);
    AmbText view = amb_text_view(value);
    const AmbString *string = amb_text_string(view);
    AmbVal result;
    if (position < 0 || string == NULL || (uint64_t)position >= string->char_len) {
        result = amb_nullary(0);
    } else {
        uint64_t offset = amb_char_offset(string, (uint64_t)position);
        uint64_t consumed;
        uint32_t code_point = amb_decode_utf8(string->data + offset, string->byte_len - offset, &consumed);
        result = amb_alloc_con(1, 1);
        amb_con_set(result, 0, amb_char(code_point));
    }
    amb_text_release(view);
    return result;
}

AmbVal amb_string_slice(AmbVal value, AmbVal start) {
    int64_t requested = amb_fixnum_operand(start);
    AmbText view = amb_text_view(value);
    const AmbString *string = amb_text_string(view);
    AmbVal result;
    if (string == NULL || (requested > 0 && (uint64_t)requested >= string->char_len)) {
        result = amb_nullary(0);
    } else if (requested <= 0) {
        result = view.value;
        if (!view.owned) {
            amb_inc(result);
        }
        return result;
    } else {
        uint64_t offset = amb_char_offset(string, (uint64_t)requested);
        AmbObj *root = string->owner != NULL ? string->owner : (AmbObj *)string;
        AmbString *slice = amb_allocate(sizeof(AmbString), 0, 0);
        slice->hdr.rc = 1;
        slice->hdr.tag = 1;
        slice->hdr.kind = AMB_KIND_STRING;
        slice->hdr.num_ptrs = 0;
        slice->byte_len = string->byte_len - offset;
        slice->char_len = string->char_len - (uint64_t)requested;
        slice->data = string->data + offset;
        slice->owner = root;
        amb_inc((AmbVal)root);
        result = (AmbVal)slice;
    }
    amb_text_release(view);
    return result;
}

AmbVal amb_string_to_list(AmbVal value) {
    AmbText view = amb_text_view(value);
    const AmbString *string = amb_text_string(view);
    uint64_t count = amb_text_chars(string);
    AmbVal result = amb_nullary(0);
    if (count > 0) {
        if (count > SIZE_MAX / sizeof(uint32_t)) {
            amb_fatal("string size overflow");
        }
        uint32_t *points = malloc((size_t)count * sizeof(uint32_t));
        if (points == NULL) {
            amb_fatal("out of memory");
        }
        uint64_t offset = 0;
        for (uint64_t index = 0; index < count; index++) {
            uint64_t consumed;
            points[index] = amb_decode_utf8(string->data + offset, string->byte_len - offset, &consumed);
            offset += consumed;
        }
        for (uint64_t index = count; index > 0; index--) {
            AmbVal cell = amb_alloc_con(1, 2);
            amb_con_set(cell, 0, amb_char(points[index - 1]));
            amb_con_set(cell, 1, result);
            result = cell;
        }
        free(points);
    }
    amb_text_release(view);
    return result;
}

AmbVal amb_list_to_string(AmbVal value) {
    if (amb_is_nil(value)) {
        return value;
    }
    if (amb_is_string_object(value)) {
        amb_inc(value);
        return value;
    }
    AmbBuffer buffer = {NULL, 0, 0};
    amb_collect_text(value, &buffer);
    AmbVal result = amb_string_new(buffer.data, buffer.length);
    free(buffer.data);
    return result;
}

static AmbVal amb_string_from_c(const char *text) {
    return amb_string_new(text, (uint64_t)strlen(text));
}

AmbVal amb_int_to_string(AmbVal value) {
    char text[32];
    snprintf(text, sizeof text, "%lld", (long long)amb_fixnum_operand(value));
    return amb_string_from_c(text);
}

AmbVal amb_float_to_string(AmbVal value) {
    double number = amb_float_value(value);
    if (isnan(number)) {
        return amb_string_from_c("NaN");
    }
    if (isinf(number)) {
        return amb_string_from_c(number > 0 ? "Infinity" : "-Infinity");
    }
    char text[64];
    snprintf(text, sizeof text, "%.17g", number);
    if (strchr(text, '.') == NULL && strchr(text, 'e') == NULL) {
        strncat(text, ".0", sizeof text - strlen(text) - 1);
    }
    return amb_string_from_c(text);
}

AmbVal amb_char_to_string(AmbVal value) {
    if (!amb_is_immediate(value) || (value & 0xffu) != 0x06u) {
        amb_fatal("expected a character");
    }
    char encoded[4];
    uint64_t count = amb_encode_utf8(amb_char_codepoint(value), encoded);
    return amb_string_new(encoded, count);
}

/* ---- effects ---- */

static void amb_write_bytes(FILE *stream, const char *bytes, uint64_t count) {
    if (count > 0 && fwrite(bytes, 1, (size_t)count, stream) != (size_t)count) {
        amb_fatal("write failed");
    }
}

static void amb_flush(FILE *stream) {
    if (fflush(stream) != 0) {
        amb_fatal("flush failed");
    }
}

AmbVal amb_io_putstr(AmbVal text, AmbVal world) {
    (void)world;
    AmbText view = amb_text_view(text);
    const AmbString *string = amb_text_string(view);
    amb_write_bytes(stdout, amb_text_data(string), amb_text_bytes(string));
    amb_flush(stdout);
    amb_text_release(view);
    return amb_nullary(0);
}

AmbVal amb_io_putstrln(AmbVal text, AmbVal world) {
    (void)world;
    AmbText view = amb_text_view(text);
    const AmbString *string = amb_text_string(view);
    amb_write_bytes(stdout, amb_text_data(string), amb_text_bytes(string));
    amb_write_bytes(stdout, "\n", 1);
    amb_flush(stdout);
    amb_text_release(view);
    return amb_nullary(0);
}

AmbVal amb_io_getline(AmbVal world) {
    (void)world;
    AmbBuffer buffer = {NULL, 0, 0};
    bool terminated = false;
    for (;;) {
        int byte = getc(stdin);
        if (byte == EOF) {
            if (ferror(stdin)) {
                amb_fatal("read from stdin failed");
            }
            break;
        }
        if (byte == '\n') {
            terminated = true;
            break;
        }
        char character = (char)byte;
        amb_buffer_push(&buffer, &character, 1);
    }
    if (terminated && buffer.length > 0 && buffer.data[buffer.length - 1] == '\r') {
        buffer.length--;
    }
    AmbVal result = amb_string_new(buffer.data, buffer.length);
    free(buffer.data);
    return result;
}

/* A NUL-terminated copy of a path, rejecting embedded NUL bytes. */
static char *amb_path_copy(const AmbString *string) {
    uint64_t length = amb_text_bytes(string);
    if (length > 0 && memchr(string->data, '\0', (size_t)length) != NULL) {
        amb_fatal("path contains a NUL byte");
    }
    char *path = malloc((size_t)length + 1);
    if (path == NULL) {
        amb_fatal("out of memory");
    }
    if (length > 0) {
        memcpy(path, string->data, (size_t)length);
    }
    path[length] = '\0';
    return path;
}

AmbVal amb_io_readfile(AmbVal path, AmbVal world) {
    (void)world;
    AmbText view = amb_text_view(path);
    char *name = amb_path_copy(amb_text_string(view));
    FILE *file = fopen(name, "rb");
    if (file == NULL) {
        amb_fatal("cannot open file for reading");
    }
    AmbBuffer buffer = {NULL, 0, 0};
    char chunk[4096];
    for (;;) {
        size_t count = fread(chunk, 1, sizeof chunk, file);
        amb_buffer_push(&buffer, chunk, (uint64_t)count);
        if (count < sizeof chunk) {
            if (ferror(file)) {
                amb_fatal("read failed");
            }
            break;
        }
    }
    if (fclose(file) != 0) {
        amb_fatal("close failed");
    }
    AmbVal result = amb_string_new(buffer.data, buffer.length);
    free(buffer.data);
    free(name);
    amb_text_release(view);
    return result;
}

AmbVal amb_io_writefile(AmbVal path, AmbVal contents, AmbVal world) {
    (void)world;
    AmbText path_view = amb_text_view(path);
    AmbText contents_view = amb_text_view(contents);
    char *name = amb_path_copy(amb_text_string(path_view));
    FILE *file = fopen(name, "wb");
    if (file == NULL) {
        amb_fatal("cannot open file for writing");
    }
    const AmbString *string = amb_text_string(contents_view);
    amb_write_bytes(file, amb_text_data(string), amb_text_bytes(string));
    if (fclose(file) != 0) {
        amb_fatal("close failed");
    }
    free(name);
    amb_text_release(path_view);
    amb_text_release(contents_view);
    return amb_nullary(0);
}

int amb_run_main(AmbVal (*entry_fn)(void)) {
    AmbVal action = entry_fn();
    AmbVal result = amb_apply1(action, AMB_ERASED_UNIT);
    amb_dec(action);
    amb_dec(result);
    if (getenv("AMB_RTS_REPORT_REUSE") != NULL) {
        fprintf(stderr, "amb_rts: reuse hits=%llu misses=%llu\n", (unsigned long long)reuse_hits, (unsigned long long)reuse_misses);
    }
    amb_flush(stdout);
    amb_flush(stderr);
    if (amb_live_objects() != 0) {
#ifdef AMB_DEBUG
        fprintf(stderr, "amb_rts: %llu object(s) still alive after main\n", (unsigned long long)amb_live_objects());
#endif
        return 1;
    }
    return 0;
}

/* ---- constructor reuse ---- */

AmbVal amb_reset(AmbVal value, uint8_t min_fields) {
    if (amb_is_heap(value)) {
        AmbObj *object = amb_object(value);
        if (object->kind == AMB_KIND_CON && object->rc == 1 && object->num_ptrs >= min_fields && getenv("AMB_RTS_FORCE_SHARE") == NULL) {
            AmbCon *con = (AmbCon *)object;
            for (uint8_t index = 0; index < con->hdr.num_ptrs; index++) {
                AmbVal field = con->fields[index];
                con->fields[index] = AMB_ERASED_UNIT;
                amb_dec(field);
            }
            con->hdr.kind = AMB_KIND_REUSE;
            reuse_hits++;
            return value;
        }
    }
    reuse_misses++;
    amb_dec(value);
    return 0;
}

AmbVal amb_reuse(AmbVal token, uint16_t tag, uint8_t num_fields) {
    if (token == 0) {
        return amb_alloc_con(tag, num_fields);
    }
    if (!amb_is_heap(token) || amb_object(token)->kind != AMB_KIND_REUSE || amb_object(token)->rc != 1) {
        amb_fatal("reuse of a value that is not a unique constructor token");
    }
    AmbCon *con = (AmbCon *)token;
    if (num_fields > con->hdr.num_ptrs) {
        amb_fatal("reuse token has too little capacity");
    }
    for (uint8_t index = 0; index < con->hdr.num_ptrs; index++) {
        if (con->fields[index] != AMB_ERASED_UNIT) {
            amb_fatal("reuse of a constructor that was not reset");
        }
    }
    if (num_fields == 0) {
        amb_free_slow(&con->hdr);
        return amb_nullary(tag);
    }
    con->hdr.kind = AMB_KIND_CON;
    con->hdr.tag = tag;
    con->hdr.num_ptrs = num_fields;
    return token;
}

uint64_t amb_reuse_hits(void) {
    return reuse_hits;
}

uint64_t amb_reuse_misses(void) {
    return reuse_misses;
}
