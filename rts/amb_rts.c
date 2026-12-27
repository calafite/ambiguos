/*
 * author: Walter Linhares
 * created: 2026-12-08
 * modified: 2026-12-27
 */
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

typedef struct {
    AmbObj *inline_buf[64];
    AmbObj **items;
    size_t len;
    size_t cap;
    bool heap_allocated;
} AmbFreeStack;

static void amb_free_stack_push(AmbFreeStack *stack, AmbVal value) {
    if (!amb_is_heap(value)) {
        return;
    }
    AmbObj *child = amb_object(value);
    if (child->rc == AMB_IMMORTAL_RC) {
        return;
    }
    if (child->rc == 0) {
#ifdef AMB_DEBUG
        amb_fatal("decrement of a freed object");
#endif
        return;
    }
    child->rc--;
    if (child->rc != 0) {
        return;
    }
    if (stack->len == stack->cap) {
        if (stack->cap > SIZE_MAX / 2 / sizeof(AmbObj *)) {
            amb_fatal("free worklist size overflow");
        }
        size_t new_cap = stack->cap * 2;
        AmbObj **grown;
        if (stack->heap_allocated) {
            grown = realloc(stack->items, new_cap * sizeof(AmbObj *));
        } else {
            grown = malloc(new_cap * sizeof(AmbObj *));
            if (grown != NULL) {
                memcpy(grown, stack->items, stack->len * sizeof(AmbObj *));
            }
        }
        if (grown == NULL) {
            amb_fatal("out of memory");
        }
        stack->items = grown;
        stack->cap = new_cap;
        stack->heap_allocated = true;
    }
    stack->items[stack->len++] = child;
}

void amb_free_slow(AmbObj *root) {
    AmbFreeStack stack;
    stack.items = stack.inline_buf;
    stack.cap = sizeof stack.inline_buf / sizeof stack.inline_buf[0];
    stack.len = 1;
    stack.heap_allocated = false;
    stack.inline_buf[0] = root;

    while (stack.len > 0) {
        AmbObj *object = stack.items[--stack.len];
        size_t size = 0;
        switch (object->kind) {
        case AMB_KIND_CON:
        case AMB_KIND_REUSE: {
            AmbCon *con = (AmbCon *)object;
            for (uint8_t index = 0; index < con->hdr.num_ptrs; index++) {
                amb_free_stack_push(&stack, con->fields[index]);
            }
            size = offsetof(AmbCon, fields) + (size_t)con->hdr.num_ptrs * sizeof(AmbVal);
            break;
        }
        case AMB_KIND_PAP: {
            AmbPap *pap = (AmbPap *)object;
            for (uint16_t index = 0; index < pap->n_args; index++) {
                amb_free_stack_push(&stack, pap->args[index]);
            }
            size = offsetof(AmbPap, args) + (size_t)pap->n_args * sizeof(AmbVal);
            break;
        }
        case AMB_KIND_FLOAT:
            size = sizeof(AmbFloat);
            break;
        case AMB_KIND_BIGINT:
            size = offsetof(AmbBigInt, limbs) + (size_t)((AmbBigInt *)object)->len * sizeof(uint32_t);
            break;
        case AMB_KIND_ARRAY: {
            AmbArray *array = (AmbArray *)object;
            for (uint64_t index = 0; index < array->len; index++) {
                amb_free_stack_push(&stack, array->elems[index]);
            }
            size = offsetof(AmbArray, elems) + (size_t)array->cap * sizeof(AmbVal);
            break;
        }
        case AMB_KIND_STRING: {
            AmbString *string = (AmbString *)object;
            if (string->owner != NULL) {
                size = sizeof(AmbString);
                amb_free_stack_push(&stack, (AmbVal)string->owner);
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

    if (stack.heap_allocated) {
        free(stack.items);
    }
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

static int64_t amb_index_operand(AmbVal value);

static AmbVal amb_fixnum_result(int64_t number) {
    if (number < AMB_FIXNUM_MIN || number > AMB_FIXNUM_MAX) {
        amb_fatal("integer out of range");
    }
    return amb_fixnum(number);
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

/* returns true only for identical non-nan float representations.
 * arguments are borrowed and the result is an immediate runtime boolean.
 */
AmbVal amb_float_pattern_eq(AmbVal left, AmbVal right) {
    double left_number = amb_float_value(left);
    double right_number = amb_float_value(right);
    return amb_bool(!isnan(left_number) && !isnan(right_number) &&
                    memcmp(&left_number, &right_number, sizeof(double)) == 0);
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

/* appends the bytes of a string or of a Nil/Cons list of characters. */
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

/* byte offset of the character at the given index (index <= char count). */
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
    int64_t position = amb_index_operand(index);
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
    int64_t requested = amb_index_operand(start);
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

/* ---- arbitrary-precision integers ---- */

/* a working integer: sign (-1, 0, +1) and a canonical little-endian base-2^32
 * magnitude (len == 0 exactly when sign == 0). the limbs are malloc'd. */
typedef struct {
    int sign;
    uint32_t *limbs;
    size_t len;
} AmbNum;

static void *amb_xalloc(size_t count, size_t size) {
    if (size != 0 && count > SIZE_MAX / size) {
        amb_fatal("integer size overflow");
    }
    size_t bytes = count * size;
    void *memory = malloc(bytes == 0 ? 1 : bytes);
    if (memory == NULL) {
        amb_fatal("out of memory");
    }
    return memory;
}

static size_t amb_trim(const uint32_t *limbs, size_t length) {
    while (length > 0 && limbs[length - 1] == 0) {
        length--;
    }
    return length;
}

static AmbNum amb_num_make(int sign, uint32_t *limbs, size_t length) {
    AmbNum number;
    number.limbs = limbs;
    number.len = amb_trim(limbs, length);
    number.sign = number.len == 0 ? 0 : sign;
    return number;
}

static void amb_num_free(AmbNum number) {
    free(number.limbs);
}

static AmbNum amb_num_from_i64(int64_t value) {
    uint32_t *limbs = amb_xalloc(2, sizeof(uint32_t));
    uint64_t magnitude = value < 0 ? (~(uint64_t)value + 1u) : (uint64_t)value;
    limbs[0] = (uint32_t)magnitude;
    limbs[1] = (uint32_t)(magnitude >> 32);
    return amb_num_make(value < 0 ? -1 : 1, limbs, 2);
}

static bool amb_is_bigint(AmbVal value) {
    return amb_is_heap(value) && amb_object(value)->kind == AMB_KIND_BIGINT;
}

static AmbNum amb_num_of(AmbVal value) {
    if (amb_is_fixnum(value)) {
        return amb_num_from_i64(amb_unfixnum(value));
    }
    if (!amb_is_bigint(value)) {
        amb_fatal("expected an integer");
    }
    const AmbBigInt *big = (const AmbBigInt *)value;
    uint32_t *limbs = amb_xalloc(big->len, sizeof(uint32_t));
    memcpy(limbs, big->limbs, (size_t)big->len * sizeof(uint32_t));
    return amb_num_make(big->sign, limbs, big->len);
}

/* consumes the number and returns the canonical value: a fixnum whenever it
 * fits, otherwise a boxed big integer. */
static AmbVal amb_num_finish(AmbNum number) {
    number.len = amb_trim(number.limbs, number.len);
    if (number.len == 0) {
        amb_num_free(number);
        return amb_fixnum(0);
    }
    if (number.len <= 2) {
        uint64_t magnitude = number.limbs[0] | (number.len == 2 ? (uint64_t)number.limbs[1] << 32 : 0);
        if (number.sign > 0 && magnitude <= (uint64_t)AMB_FIXNUM_MAX) {
            amb_num_free(number);
            return amb_fixnum((int64_t)magnitude);
        }
        if (number.sign < 0 && magnitude <= (uint64_t)AMB_FIXNUM_MAX + 1u) {
            amb_num_free(number);
            return amb_fixnum(-(int64_t)magnitude);
        }
    }
    if (number.len > UINT32_MAX) {
        amb_fatal("integer size overflow");
    }
    AmbBigInt *big = amb_allocate(offsetof(AmbBigInt, limbs), number.len, sizeof(uint32_t));
    big->hdr.rc = 1;
    big->hdr.tag = 0;
    big->hdr.kind = AMB_KIND_BIGINT;
    big->hdr.num_ptrs = 0;
    big->sign = number.sign < 0 ? -1 : 1;
    big->len = (uint32_t)number.len;
    memcpy(big->limbs, number.limbs, number.len * sizeof(uint32_t));
    amb_num_free(number);
    return (AmbVal)big;
}

static int amb_mag_cmp(const uint32_t *a, size_t la, const uint32_t *b, size_t lb) {
    if (la != lb) {
        return la < lb ? -1 : 1;
    }
    for (size_t index = la; index > 0; index--) {
        if (a[index - 1] != b[index - 1]) {
            return a[index - 1] < b[index - 1] ? -1 : 1;
        }
    }
    return 0;
}

static AmbNum amb_mag_add(const uint32_t *a, size_t la, const uint32_t *b, size_t lb) {
    size_t length = (la > lb ? la : lb);
    if (length == SIZE_MAX) {
        amb_fatal("integer size overflow");
    }
    length++;
    uint32_t *limbs = amb_xalloc(length, sizeof(uint32_t));
    uint64_t carry = 0;
    for (size_t index = 0; index < length; index++) {
        uint64_t sum = carry + (index < la ? a[index] : 0) + (index < lb ? b[index] : 0);
        limbs[index] = (uint32_t)sum;
        carry = sum >> 32;
    }
    return amb_num_make(1, limbs, length);
}

/* a - b for a >= b. */
static AmbNum amb_mag_sub(const uint32_t *a, size_t la, const uint32_t *b, size_t lb) {
    uint32_t *limbs = amb_xalloc(la, sizeof(uint32_t));
    uint64_t borrow = 0;
    for (size_t index = 0; index < la; index++) {
        uint64_t difference = (uint64_t)a[index] - (index < lb ? b[index] : 0) - borrow;
        limbs[index] = (uint32_t)difference;
        borrow = (difference >> 63) & 1u;
    }
    return amb_num_make(1, limbs, la);
}

static AmbNum amb_mag_mul(const uint32_t *a, size_t la, const uint32_t *b, size_t lb) {
    if (la > SIZE_MAX - lb) {
        amb_fatal("integer size overflow");
    }
    size_t length = la + lb;
    uint32_t *limbs = amb_xalloc(length, sizeof(uint32_t));
    memset(limbs, 0, length * sizeof(uint32_t));
    for (size_t i = 0; i < la; i++) {
        uint64_t carry = 0;
        for (size_t j = 0; j < lb; j++) {
            uint64_t product = (uint64_t)a[i] * b[j] + limbs[i + j] + carry;
            limbs[i + j] = (uint32_t)product;
            carry = product >> 32;
        }
        limbs[i + lb] = (uint32_t)carry;
    }
    return amb_num_make(1, limbs, length);
}

/* divides the magnitude in place by a small divisor and returns the remainder. */
static uint32_t amb_mag_divmod_small(uint32_t *limbs, size_t length, uint32_t divisor) {
    uint64_t remainder = 0;
    for (size_t index = length; index > 0; index--) {
        uint64_t current = (remainder << 32) | limbs[index - 1];
        limbs[index - 1] = (uint32_t)(current / divisor);
        remainder = current % divisor;
    }
    return (uint32_t)remainder;
}

/* limbs = limbs * multiplier + addend; the buffer must have room for one more limb. */
static void amb_mag_mul_small_add(uint32_t *limbs, size_t *length, uint32_t multiplier, uint32_t addend) {
    uint64_t carry = addend;
    for (size_t index = 0; index < *length; index++) {
        uint64_t product = (uint64_t)limbs[index] * multiplier + carry;
        limbs[index] = (uint32_t)product;
        carry = product >> 32;
    }
    if (carry != 0) {
        limbs[*length] = (uint32_t)carry;
        (*length)++;
    }
}

static AmbNum amb_mag_shift_left(const uint32_t *a, size_t la, uint64_t bits) {
    uint64_t whole = bits / 32;
    unsigned part = (unsigned)(bits % 32);
    if (whole > (uint64_t)(SIZE_MAX / sizeof(uint32_t)) - 3 || la > SIZE_MAX / sizeof(uint32_t) - (size_t)whole - 3) {
        amb_fatal("integer size overflow");
    }
    size_t length = la + (size_t)whole + 1;
    uint32_t *limbs = amb_xalloc(length, sizeof(uint32_t));
    memset(limbs, 0, length * sizeof(uint32_t));
    for (size_t index = 0; index < la; index++) {
        uint64_t shifted = (uint64_t)a[index] << part;
        limbs[index + (size_t)whole] |= (uint32_t)shifted;
        limbs[index + (size_t)whole + 1] |= (uint32_t)(shifted >> 32);
    }
    return amb_num_make(1, limbs, length);
}

/* unsigned division by binary long division. */
static void amb_mag_divmod(const uint32_t *a, size_t la, const uint32_t *b, size_t lb, AmbNum *quotient, AmbNum *remainder) {
    if (amb_mag_cmp(a, la, b, lb) < 0) {
        uint32_t *copy = amb_xalloc(la == 0 ? 1 : la, sizeof(uint32_t));
        if (la > 0) {
            memcpy(copy, a, la * sizeof(uint32_t));
        }
        *quotient = amb_num_make(1, amb_xalloc(1, sizeof(uint32_t)), 0);
        *remainder = amb_num_make(1, copy, la);
        return;
    }
    if (lb == 1) {
        uint32_t *copy = amb_xalloc(la, sizeof(uint32_t));
        memcpy(copy, a, la * sizeof(uint32_t));
        uint32_t rest = amb_mag_divmod_small(copy, la, b[0]);
        uint32_t *rest_limbs = amb_xalloc(1, sizeof(uint32_t));
        rest_limbs[0] = rest;
        *quotient = amb_num_make(1, copy, la);
        *remainder = amb_num_make(1, rest_limbs, 1);
        return;
    }
    if (la > SIZE_MAX / 32) {
        amb_fatal("integer size overflow");
    }
    uint32_t *q = amb_xalloc(la, sizeof(uint32_t));
    memset(q, 0, la * sizeof(uint32_t));
    uint32_t *r = amb_xalloc(lb + 1, sizeof(uint32_t));
    memset(r, 0, (lb + 1) * sizeof(uint32_t));
    for (size_t bit = la * 32; bit > 0; bit--) {
        size_t position = bit - 1;
        uint32_t carry = (a[position / 32] >> (position % 32)) & 1u;
        for (size_t index = 0; index <= lb; index++) {
            uint32_t next = r[index] >> 31;
            r[index] = (r[index] << 1) | carry;
            carry = next;
        }
        size_t rl = amb_trim(r, lb + 1);
        if (amb_mag_cmp(r, rl, b, lb) >= 0) {
            uint64_t borrow = 0;
            for (size_t index = 0; index < rl; index++) {
                uint64_t difference = (uint64_t)r[index] - (index < lb ? b[index] : 0) - borrow;
                r[index] = (uint32_t)difference;
                borrow = (difference >> 63) & 1u;
            }
            q[position / 32] |= (uint32_t)1 << (position % 32);
        }
    }
    *quotient = amb_num_make(1, q, la);
    *remainder = amb_num_make(1, r, lb + 1);
}

static AmbNum amb_num_neg(AmbNum number) {
    number.sign = -number.sign;
    return number;
}

static AmbNum amb_num_copy(AmbNum number) {
    uint32_t *limbs = amb_xalloc(number.len == 0 ? 1 : number.len, sizeof(uint32_t));
    if (number.len > 0) {
        memcpy(limbs, number.limbs, number.len * sizeof(uint32_t));
    }
    AmbNum copy = {number.sign, limbs, number.len};
    return copy;
}

static int amb_num_cmp(AmbNum a, AmbNum b) {
    if (a.sign != b.sign) {
        return a.sign < b.sign ? -1 : 1;
    }
    int magnitude = amb_mag_cmp(a.limbs, a.len, b.limbs, b.len);
    return a.sign < 0 ? -magnitude : magnitude;
}

/* a + b, not consuming either operand. */
static AmbNum amb_num_add(AmbNum a, AmbNum b) {
    if (a.sign == 0) {
        return amb_num_copy(b);
    }
    if (b.sign == 0) {
        return amb_num_copy(a);
    }
    if (a.sign == b.sign) {
        AmbNum sum = amb_mag_add(a.limbs, a.len, b.limbs, b.len);
        return amb_num_make(a.sign, sum.limbs, sum.len);
    }
    int order = amb_mag_cmp(a.limbs, a.len, b.limbs, b.len);
    if (order == 0) {
        return amb_num_make(1, amb_xalloc(1, sizeof(uint32_t)), 0);
    }
    AmbNum difference = order > 0 ? amb_mag_sub(a.limbs, a.len, b.limbs, b.len) : amb_mag_sub(b.limbs, b.len, a.limbs, a.len);
    return amb_num_make(order > 0 ? a.sign : b.sign, difference.limbs, difference.len);
}

static AmbNum amb_num_mul(AmbNum a, AmbNum b) {
    if (a.sign == 0 || b.sign == 0) {
        return amb_num_make(1, amb_xalloc(1, sizeof(uint32_t)), 0);
    }
    AmbNum product = amb_mag_mul(a.limbs, a.len, b.limbs, b.len);
    return amb_num_make(a.sign * b.sign, product.limbs, product.len);
}

/* returns the integer quotient and remainder with borrowed inputs and owned outputs.
 * a zero divisor yields a zero quotient and a remainder equal to the dividend. */
static void amb_num_divmod(AmbNum a, AmbNum b, AmbNum *quotient, AmbNum *remainder) {
    if (b.sign == 0) {
        *quotient = amb_num_make(1, amb_xalloc(1, sizeof(uint32_t)), 0);
        *remainder = amb_num_copy(a);
        return;
    }
    if (a.sign == 0) {
        *quotient = amb_num_make(1, amb_xalloc(1, sizeof(uint32_t)), 0);
        *remainder = amb_num_make(1, amb_xalloc(1, sizeof(uint32_t)), 0);
        return;
    }
    AmbNum q;
    AmbNum r;
    amb_mag_divmod(a.limbs, a.len, b.limbs, b.len, &q, &r);
    if (a.sign * b.sign > 0) {
        *quotient = amb_num_make(1, q.limbs, q.len);
        *remainder = amb_num_make(a.sign, r.limbs, r.len);
        return;
    }
    if (r.sign == 0) {
        *quotient = amb_num_make(-1, q.limbs, q.len);
        *remainder = r;
        return;
    }
    uint32_t one = 1;
    AmbNum bumped = amb_mag_add(q.limbs, q.len, &one, 1);
    amb_num_free(q);
    AmbNum adjusted = amb_mag_sub(b.limbs, b.len, r.limbs, r.len);
    amb_num_free(r);
    *quotient = amb_num_make(-1, bumped.limbs, bumped.len);
    *remainder = amb_num_make(b.sign, adjusted.limbs, adjusted.len);
}

static bool amb_both_fixnum(AmbVal left, AmbVal right) {
    return amb_is_fixnum(left) && amb_is_fixnum(right);
}

static int amb_compare(AmbVal left, AmbVal right) {
    if (amb_both_fixnum(left, right)) {
        int64_t a = amb_unfixnum(left);
        int64_t b = amb_unfixnum(right);
        return a < b ? -1 : (a > b ? 1 : 0);
    }
    AmbNum a = amb_num_of(left);
    AmbNum b = amb_num_of(right);
    int order = amb_num_cmp(a, b);
    amb_num_free(a);
    amb_num_free(b);
    return order;
}

static AmbVal amb_binary(AmbVal left, AmbVal right, AmbNum (*operation)(AmbNum, AmbNum)) {
    AmbNum a = amb_num_of(left);
    AmbNum b = amb_num_of(right);
    AmbNum result = operation(a, b);
    amb_num_free(a);
    amb_num_free(b);
    return amb_num_finish(result);
}

static AmbNum amb_num_sub_op(AmbNum a, AmbNum b) {
    return amb_num_add(a, amb_num_neg(b));
}

AmbVal amb_int_add(AmbVal left, AmbVal right) {
    if (amb_both_fixnum(left, right)) {
        int64_t result;
        if (!__builtin_add_overflow(amb_unfixnum(left), amb_unfixnum(right), &result) && result >= AMB_FIXNUM_MIN && result <= AMB_FIXNUM_MAX) {
            return amb_fixnum(result);
        }
    }
    return amb_binary(left, right, amb_num_add);
}

AmbVal amb_int_sub(AmbVal left, AmbVal right) {
    if (amb_both_fixnum(left, right)) {
        int64_t result;
        if (!__builtin_sub_overflow(amb_unfixnum(left), amb_unfixnum(right), &result) && result >= AMB_FIXNUM_MIN && result <= AMB_FIXNUM_MAX) {
            return amb_fixnum(result);
        }
    }
    return amb_binary(left, right, amb_num_sub_op);
}

AmbVal amb_int_mul(AmbVal left, AmbVal right) {
    if (amb_both_fixnum(left, right)) {
        int64_t result;
        if (!__builtin_mul_overflow(amb_unfixnum(left), amb_unfixnum(right), &result) && result >= AMB_FIXNUM_MIN && result <= AMB_FIXNUM_MAX) {
            return amb_fixnum(result);
        }
    }
    return amb_binary(left, right, amb_num_mul);
}

AmbVal amb_int_neg(AmbVal value) {
    if (amb_is_fixnum(value) && amb_unfixnum(value) != AMB_FIXNUM_MIN) {
        return amb_fixnum(-amb_unfixnum(value));
    }
    return amb_num_finish(amb_num_neg(amb_num_of(value)));
}

/* computes one integer quotient or remainder, using fixnums when they fit.
 * zero division gives a zero quotient and the original dividend as remainder. */
static AmbVal amb_divmod(AmbVal left, AmbVal right, bool want_quotient) {
    if (amb_both_fixnum(left, right)) {
        int64_t dividend = amb_unfixnum(left);
        int64_t divisor = amb_unfixnum(right);
        if (divisor == 0) {
            return amb_fixnum(want_quotient ? 0 : dividend);
        }
        if (!(dividend == AMB_FIXNUM_MIN && divisor == -1)) {
            int64_t quotient = dividend / divisor;
            int64_t remainder = dividend % divisor;
            if (remainder != 0 && ((remainder < 0) != (divisor < 0))) {
                quotient -= 1;
                remainder += divisor;
            }
            return amb_fixnum(want_quotient ? quotient : remainder);
        }
    }
    AmbNum a = amb_num_of(left);
    AmbNum b = amb_num_of(right);
    AmbNum quotient;
    AmbNum remainder;
    amb_num_divmod(a, b, &quotient, &remainder);
    amb_num_free(a);
    amb_num_free(b);
    if (want_quotient) {
        amb_num_free(remainder);
        return amb_num_finish(quotient);
    }
    amb_num_free(quotient);
    return amb_num_finish(remainder);
}

AmbVal amb_int_div(AmbVal left, AmbVal right) {
    return amb_divmod(left, right, true);
}

AmbVal amb_int_mod(AmbVal left, AmbVal right) {
    return amb_divmod(left, right, false);
}

AmbVal amb_int_pow(AmbVal base, AmbVal exponent) {
    AmbNum e = amb_num_of(exponent);
    if (e.sign < 0) {
        amb_num_free(e);
        return amb_fixnum(0);
    }
    if (e.sign == 0) {
        amb_num_free(e);
        return amb_fixnum(1);
    }
    AmbNum b = amb_num_of(base);
    if (b.sign == 0 || (b.len == 1 && b.limbs[0] == 1)) {
        bool odd = (e.limbs[0] & 1u) != 0;
        int sign = b.sign;
        amb_num_free(e);
        amb_num_free(b);
        if (sign == 0) {
            return amb_fixnum(0);
        }
        return amb_fixnum(sign < 0 && odd ? -1 : 1);
    }
    /* square-and-multiply over every bit of the exponent, lowest first. */
    size_t top_limb = e.len - 1;
    unsigned top_bit = 31;
    while (((e.limbs[top_limb] >> top_bit) & 1u) == 0) {
        top_bit--;
    }
    AmbNum result = amb_num_from_i64(1);
    AmbNum factor = b;
    for (size_t limb = 0; limb <= top_limb; limb++) {
        unsigned last = limb == top_limb ? top_bit : 31;
        for (unsigned bit = 0; bit <= last; bit++) {
            if (((e.limbs[limb] >> bit) & 1u) != 0) {
                AmbNum next = amb_num_mul(result, factor);
                amb_num_free(result);
                result = next;
            }
            if (!(limb == top_limb && bit == top_bit)) {
                AmbNum next = amb_num_mul(factor, factor);
                amb_num_free(factor);
                factor = next;
            }
        }
    }
    amb_num_free(e);
    amb_num_free(factor);
    return amb_num_finish(result);
}

AmbVal amb_int_eq(AmbVal left, AmbVal right) {
    return amb_bool(amb_compare(left, right) == 0);
}

AmbVal amb_int_ne(AmbVal left, AmbVal right) {
    return amb_bool(amb_compare(left, right) != 0);
}

AmbVal amb_int_lt(AmbVal left, AmbVal right) {
    return amb_bool(amb_compare(left, right) < 0);
}

AmbVal amb_int_le(AmbVal left, AmbVal right) {
    return amb_bool(amb_compare(left, right) <= 0);
}

AmbVal amb_int_gt(AmbVal left, AmbVal right) {
    return amb_bool(amb_compare(left, right) > 0);
}

AmbVal amb_int_ge(AmbVal left, AmbVal right) {
    return amb_bool(amb_compare(left, right) >= 0);
}

AmbVal amb_int_from_decimal(const char *digits, uint64_t length) {
    if (digits == NULL) {
        amb_fatal("malformed decimal integer");
    }
    uint64_t offset = 0;
    int sign = 1;
    if (length > 0 && digits[0] == '-') {
        sign = -1;
        offset = 1;
    }
    if (offset >= length) {
        amb_fatal("malformed decimal integer");
    }
    for (uint64_t index = offset; index < length; index++) {
        if (digits[index] < '0' || digits[index] > '9') {
            amb_fatal("malformed decimal integer");
        }
    }
    uint64_t count = length - offset;
    if (count > SIZE_MAX / 2) {
        amb_fatal("integer size overflow");
    }
    size_t capacity = (size_t)(count / 9) + 2;
    uint32_t *limbs = amb_xalloc(capacity, sizeof(uint32_t));
    size_t used = 0;
    uint64_t position = offset;
    while (position < length) {
        uint64_t take = length - position < 9 ? length - position : 9;
        uint32_t chunk = 0;
        uint32_t scale = 1;
        for (uint64_t index = 0; index < take; index++) {
            chunk = chunk * 10u + (uint32_t)(digits[position + index] - '0');
            scale *= 10u;
        }
        amb_mag_mul_small_add(limbs, &used, scale, chunk);
        position += take;
    }
    return amb_num_finish(amb_num_make(sign, limbs, used));
}

AmbVal amb_int_to_string(AmbVal value) {
    if (amb_is_fixnum(value)) {
        char text[32];
        snprintf(text, sizeof text, "%lld", (long long)amb_unfixnum(value));
        return amb_string_from_c(text);
    }
    AmbNum number = amb_num_of(value);
    if (number.len > SIZE_MAX / 8) {
        amb_fatal("integer size overflow");
    }
    size_t chunks = number.len * 4 / 3 + 2;
    uint32_t *parts = amb_xalloc(chunks, sizeof(uint32_t));
    size_t count = 0;
    size_t length = number.len;
    while (length > 0) {
        parts[count++] = amb_mag_divmod_small(number.limbs, length, 1000000000u);
        length = amb_trim(number.limbs, length);
    }
    if (count > (SIZE_MAX - 2) / 9) {
        amb_fatal("integer size overflow");
    }
    char *text = amb_xalloc(count * 9 + 2, 1);
    size_t written = 0;
    if (number.sign < 0) {
        text[written++] = '-';
    }
    for (size_t index = count; index > 0; index--) {
        written += (size_t)sprintf(text + written, index == count ? "%u" : "%09u", (unsigned)parts[index - 1]);
    }
    AmbVal result = amb_string_new(text, (uint64_t)written);
    free(text);
    free(parts);
    amb_num_free(number);
    return result;
}

/* position-like arguments (string indices) clamp big values to the int64 range. */
static int64_t amb_index_operand(AmbVal value) {
    if (amb_is_fixnum(value)) {
        return amb_unfixnum(value);
    }
    if (!amb_is_bigint(value)) {
        amb_fatal("expected an integer");
    }
    return ((const AmbBigInt *)value)->sign < 0 ? INT64_MIN : INT64_MAX;
}

/* ---- arrays ---- */

static AmbArray *amb_expect_array(AmbVal value) {
    if (!amb_is_heap(value) || amb_object(value)->kind != AMB_KIND_ARRAY) {
        amb_fatal("expected an array");
    }
    return (AmbArray *)value;
}

static AmbArray *amb_array_allocate(uint64_t length) {
    if (length > (uint64_t)((SIZE_MAX - offsetof(AmbArray, elems)) / sizeof(AmbVal))) {
        amb_fatal("array length out of range");
    }
    AmbArray *array = amb_allocate(offsetof(AmbArray, elems), (size_t)length, sizeof(AmbVal));
    array->hdr.rc = 1;
    array->hdr.tag = 0;
    array->hdr.kind = AMB_KIND_ARRAY;
    array->hdr.num_ptrs = 0;
    array->len = length;
    array->cap = length;
    return array;
}

static uint64_t amb_array_position(const AmbArray *array, AmbVal index) {
    int64_t position = amb_index_operand(index);
    if (position < 0 || (uint64_t)position >= array->len) {
        amb_fatal("array index out of bounds");
    }
    return (uint64_t)position;
}

AmbVal amb_array_new(AmbVal length, AmbVal initial) {
    int64_t requested = amb_index_operand(length);
    if (requested < 0 || requested > AMB_FIXNUM_MAX) {
        amb_fatal("array length out of range");
    }
    AmbArray *array = amb_array_allocate((uint64_t)requested);
    for (uint64_t index = 0; index < array->len; index++) {
        array->elems[index] = initial;
        amb_inc(initial);
    }
    return (AmbVal)array;
}

AmbVal amb_array_length(AmbVal array) {
    return amb_fixnum((int64_t)amb_expect_array(array)->len);
}

AmbVal amb_array_get(AmbVal array, AmbVal index) {
    AmbArray *checked = amb_expect_array(array);
    AmbVal element = checked->elems[amb_array_position(checked, index)];
    amb_inc(element);
    return element;
}

AmbVal amb_array_set(AmbVal array, AmbVal index, AmbVal value) {
    AmbArray *checked = amb_expect_array(array);
    uint64_t position = amb_array_position(checked, index);
    if (checked->hdr.rc == 1) {
        AmbVal old = checked->elems[position];
        checked->elems[position] = value;
        amb_dec(old);
        return array;
    }
    AmbArray *copy = amb_array_allocate(checked->len);
    for (uint64_t slot = 0; slot < checked->len; slot++) {
        if (slot == position) {
            copy->elems[slot] = value;
        } else {
            copy->elems[slot] = checked->elems[slot];
            amb_inc(copy->elems[slot]);
        }
    }
    amb_dec(array);
    return (AmbVal)copy;
}

static double amb_num_to_double(AmbNum number) {
    double result = 0.0;
    for (size_t index = number.len; index > 0; index--) {
        result = result * 4294967296.0 + (double)number.limbs[index - 1];
    }
    return number.sign < 0 ? -result : result;
}

AmbVal amb_int_to_float(AmbVal value) {
    if (amb_is_fixnum(value)) {
        return amb_float_new((double)amb_unfixnum(value));
    }
    AmbNum number = amb_num_of(value);
    double result = amb_num_to_double(number);
    amb_num_free(number);
    return amb_float_new(result);
}

/* the exact integer value of an integral, finite double, from its bits. */
static AmbVal amb_integral_to_int(double integral) {
    if (integral > -4611686018427387904.0 && integral < 4611686018427387904.0) {
        return amb_fixnum((int64_t)integral);
    }
    uint64_t bits;
    memcpy(&bits, &integral, sizeof bits);
    int sign = (bits >> 63) != 0 ? -1 : 1;
    uint64_t exponent = (bits >> 52) & 0x7ffu;
    uint64_t significand = (bits & (((uint64_t)1 << 52) - 1)) | ((uint64_t)1 << 52);
    uint64_t shift = exponent - 1075;
    uint32_t limbs[2] = {(uint32_t)significand, (uint32_t)(significand >> 32)};
    AmbNum shifted = amb_mag_shift_left(limbs, 2, shift);
    return amb_num_finish(amb_num_make(sign, shifted.limbs, shifted.len));
}

/* rounds a finite IEEE float to the nearest integer; non-finite values become zero. */
AmbVal amb_float_to_int(AmbVal value) {
    double number = amb_float_value(value);
    return isfinite(number) ? amb_integral_to_int(nearbyint(number)) : amb_fixnum(0);
}

/* truncates a finite IEEE float toward zero; non-finite values become zero. */
AmbVal amb_float_truncate(AmbVal value) {
    double number = amb_float_value(value);
    return isfinite(number) ? amb_integral_to_int(trunc(number)) : amb_fixnum(0);
}

/* stores exact decimal intermediates in 1024 bits; the algorithm needs at most 776. */
typedef struct {
    uint32_t limbs[32];
    size_t len;
} AmbFloatBig;

/* stores an unsigned value in normalized fixed-limb storage and resets its prior length. */
static void amb_fbig_set_u64(AmbFloatBig *a, uint64_t value) {
    a->len = 0;
    if (value == 0) {
        return;
    }
    a->limbs[0] = (uint32_t)(value & 0xffffffffu);
    a->len = 1;
    uint32_t high = (uint32_t)(value >> 32);
    if (high != 0) {
        a->limbs[1] = high;
        a->len = 2;
    }
}

/* shifts a normalized integer in place; callers keep the result within fixed storage. */
static void amb_fbig_shift_left(AmbFloatBig *a, unsigned int bits) {
    if (a->len == 0 || bits == 0) {
        return;
    }
    size_t word_shift = (size_t)(bits / 32u);
    unsigned int bit_shift = bits % 32u;
    if (bit_shift == 0) {
        for (size_t i = a->len; i > 0; i--) {
            a->limbs[i - 1 + word_shift] = a->limbs[i - 1];
        }
        for (size_t i = 0; i < word_shift; i++) {
            a->limbs[i] = 0;
        }
        a->len += word_shift;
        return;
    }
    uint32_t top = a->limbs[a->len - 1] >> (32u - bit_shift);
    for (size_t i = a->len - 1; i > 0; i--) {
        a->limbs[i + word_shift] = (a->limbs[i] << bit_shift) | (a->limbs[i - 1] >> (32u - bit_shift));
    }
    a->limbs[word_shift] = a->limbs[0] << bit_shift;
    for (size_t i = 0; i < word_shift; i++) {
        a->limbs[i] = 0;
    }
    a->len += word_shift;
    if (top != 0) {
        a->limbs[a->len] = top;
        a->len++;
    }
}

/* multiplies in place with a 64-bit carry; the caller keeps the result within fixed storage. */
static void amb_fbig_mul_u32(AmbFloatBig *a, uint32_t factor) {
    if (a->len == 0 || factor == 1) {
        return;
    }
    if (factor == 0) {
        a->len = 0;
        return;
    }
    uint64_t carry = 0;
    for (size_t i = 0; i < a->len; i++) {
        uint64_t prod = (uint64_t)a->limbs[i] * (uint64_t)factor + carry;
        a->limbs[i] = (uint32_t)(prod & 0xffffffffu);
        carry = prod >> 32;
    }
    if (carry != 0) {
        a->limbs[a->len] = (uint32_t)carry;
        a->len++;
    }
}

/* multiplies by powers of five in chunks whose factors fit in 32 bits. */
static void amb_fbig_mul_pow5(AmbFloatBig *a, unsigned int exponent) {
    while (exponent >= 13u) {
        amb_fbig_mul_u32(a, 1220703125u);
        exponent -= 13u;
    }
    if (exponent > 0) {
        uint32_t rem = 1u;
        while (exponent > 0) {
            rem *= 5u;
            exponent--;
        }
        amb_fbig_mul_u32(a, rem);
    }
}

/* compares normalized integers and returns a negative, zero, or positive result. */
static int amb_fbig_cmp(const AmbFloatBig *a, const AmbFloatBig *b) {
    if (a->len < b->len) {
        return -1;
    }
    if (a->len > b->len) {
        return 1;
    }
    for (size_t i = a->len; i > 0; i--) {
        uint32_t av = a->limbs[i - 1];
        uint32_t bv = b->limbs[i - 1];
        if (av < bv) {
            return -1;
        }
        if (av > bv) {
            return 1;
        }
    }
    return 0;
}

/* adds two operands into separate output storage and leaves a normalized result. */
static void amb_fbig_add(AmbFloatBig *out, const AmbFloatBig *a, const AmbFloatBig *b) {
    size_t max_len = a->len > b->len ? a->len : b->len;
    uint64_t carry = 0;
    for (size_t i = 0; i < max_len; i++) {
        uint64_t av = i < a->len ? (uint64_t)a->limbs[i] : 0;
        uint64_t bv = i < b->len ? (uint64_t)b->limbs[i] : 0;
        uint64_t sum = av + bv + carry;
        out->limbs[i] = (uint32_t)(sum & 0xffffffffu);
        carry = sum >> 32;
    }
    out->len = max_len;
    if (carry != 0) {
        out->limbs[out->len] = (uint32_t)carry;
        out->len++;
    }
}

/* subtracts the second integer in place; the caller guarantees the first is at least as large. */
static void amb_fbig_sub_in_place(AmbFloatBig *a, const AmbFloatBig *b) {
    uint64_t borrow = 0;
    for (size_t i = 0; i < a->len; i++) {
        uint64_t bi = i < b->len ? (uint64_t)b->limbs[i] : 0;
        uint64_t ai = (uint64_t)a->limbs[i];
        uint64_t sub = bi + borrow;
        if (ai >= sub) {
            a->limbs[i] = (uint32_t)(ai - sub);
            borrow = 0;
        } else {
            a->limbs[i] = (uint32_t)((((uint64_t)1 << 32) + ai) - sub);
            borrow = 1;
        }
    }
    while (a->len > 0 && a->limbs[a->len - 1] == 0) {
        a->len--;
    }
}

/* extracts one decimal digit by repeated subtraction. the denominator is nonzero,
   so the quotient is at most nine and the remainder stays in the numerator. */
static uint32_t amb_fbig_divmod_digit(AmbFloatBig *numerator, const AmbFloatBig *denominator) {
    uint32_t digit = 0;
    while (amb_fbig_cmp(numerator, denominator) >= 0) {
        amb_fbig_sub_in_place(numerator, denominator);
        digit++;
    }
    return digit;
}

/* returns the highest set-bit index for a nonzero 64-bit integer. */
static int amb_float_highest_bit(uint64_t value) {
    int index = 0;
    if ((value >> 32) != 0) {
        value >>= 32;
        index += 32;
    }
    if ((value >> 16) != 0) {
        value >>= 16;
        index += 16;
    }
    if ((value >> 8) != 0) {
        value >>= 8;
        index += 8;
    }
    if ((value >> 4) != 0) {
        value >>= 4;
        index += 4;
    }
    if ((value >> 2) != 0) {
        value >>= 2;
        index += 2;
    }
    if ((value >> 1) != 0) {
        index += 1;
    }
    return index;
}

/* copies literal bytes without a terminator; the caller provides enough output space. */
static size_t amb_float_copy_literal(char *out, const char *lit) {
    size_t len = strlen(lit);
    memcpy(out, lit, len);
    return len;
}

/* writes a signed decimal integer without a plus sign and returns the number of bytes written. */
static size_t amb_float_write_signed_int(char *out, int value) {
    size_t pos = 0;
    unsigned int mag;
    if (value < 0) {
        out[pos++] = '-';
        mag = 0u - (unsigned int)value;
    } else {
        mag = (unsigned int)value;
    }
    char rev[16];
    size_t rev_len = 0;
    do {
        rev[rev_len++] = (char)('0' + (mag % 10u));
        mag /= 10u;
    } while (mag > 0);
    while (rev_len > 0) {
        out[pos++] = rev[--rev_len];
    }
    return pos;
}

/* applies GHC's Burger-Dybvig intervals to finite nonzero values and writes
   their shortest digits and base-ten exponent to caller-provided outputs. */
static void amb_float_to_digits(uint64_t raw_exp, uint64_t raw_frac, char *digits, size_t *out_len, int *out_k) {
    uint64_t f;
    int e;
    if (raw_exp > 0) {
        f = ((uint64_t)1 << 52) | raw_frac;
        e = (int)raw_exp - 1075;
    } else {
        f = raw_frac;
        e = -1074;
    }
    bool unequal = (raw_exp >= 2 && raw_frac == 0);
    int ilog2_f = amb_float_highest_bit(f);
    int64_t scaled = (int64_t)(e + ilog2_f) * 8651;
    int64_t quot = scaled / 28738;
    int k = (int)(quot >= 0 ? quot + 1 : quot);
    int r_exp2 = e + (unequal ? 2 : 1);
    int s_exp2 = unequal ? 2 : 1;
    int mup_exp2 = e + (unequal ? 1 : 0);
    int mdn_exp2 = e;
    if (k >= 0) {
        s_exp2 += k;
    } else {
        r_exp2 += -k;
        mup_exp2 += -k;
        mdn_exp2 += -k;
    }
    int min_exp2 = mdn_exp2 < s_exp2 ? mdn_exp2 : s_exp2;
    r_exp2 -= min_exp2;
    s_exp2 -= min_exp2;
    mup_exp2 -= min_exp2;
    mdn_exp2 -= min_exp2;
    AmbFloatBig r;
    AmbFloatBig s;
    AmbFloatBig mup;
    AmbFloatBig mdn;
    if (k >= 0) {
        amb_fbig_set_u64(&r, f);
        amb_fbig_shift_left(&r, (unsigned int)r_exp2);
        amb_fbig_set_u64(&mup, 1);
        amb_fbig_shift_left(&mup, (unsigned int)mup_exp2);
        amb_fbig_set_u64(&mdn, 1);
        amb_fbig_shift_left(&mdn, (unsigned int)mdn_exp2);
        amb_fbig_set_u64(&s, 1);
        amb_fbig_mul_pow5(&s, (unsigned int)k);
        amb_fbig_shift_left(&s, (unsigned int)s_exp2);
    } else {
        AmbFloatBig pow5;
        amb_fbig_set_u64(&pow5, 1);
        amb_fbig_mul_pow5(&pow5, (unsigned int)(-k));
        mdn = pow5;
        amb_fbig_shift_left(&mdn, (unsigned int)mdn_exp2);
        mup = pow5;
        amb_fbig_shift_left(&mup, (unsigned int)mup_exp2);
        amb_fbig_set_u64(&r, f);
        amb_fbig_mul_pow5(&r, (unsigned int)(-k));
        amb_fbig_shift_left(&r, (unsigned int)r_exp2);
        amb_fbig_set_u64(&s, 1);
        amb_fbig_shift_left(&s, (unsigned int)s_exp2);
    }
    AmbFloatBig sum;
    amb_fbig_add(&sum, &r, &mup);
    while (amb_fbig_cmp(&sum, &s) > 0) {
        amb_fbig_mul_u32(&s, 10u);
        k++;
    }
    size_t len = 0;
    for (;;) {
        amb_fbig_mul_u32(&r, 10u);
        uint32_t d = amb_fbig_divmod_digit(&r, &s);
        amb_fbig_mul_u32(&mup, 10u);
        amb_fbig_mul_u32(&mdn, 10u);
        bool low = amb_fbig_cmp(&r, &mdn) < 0;
        amb_fbig_add(&sum, &r, &mup);
        bool high = amb_fbig_cmp(&sum, &s) > 0;
        if (!low && !high) {
            digits[len++] = (char)('0' + d);
            continue;
        }
        if (low && !high) {
            digits[len++] = (char)('0' + d);
        } else if (!low && high) {
            digits[len++] = (char)('0' + d + 1u);
        } else {
            amb_fbig_shift_left(&r, 1u);
            digits[len++] = (char)('0' + (amb_fbig_cmp(&r, &s) < 0 ? d : d + 1u));
        }
        break;
    }
    *out_len = len;
    *out_k = k;
}

/* formats finite and special values with Haskell show notation into caller
   storage and returns the number of bytes written. */
static size_t amb_format_double(double value, char *out) {
    uint64_t bits;
    memcpy(&bits, &value, sizeof bits);
    bool sign = (bits >> 63) != 0;
    uint64_t raw_exp = (bits >> 52) & 0x7ffu;
    uint64_t raw_frac = bits & (((uint64_t)1 << 52) - 1u);
    if (raw_exp == 0x7ffu) {
        if (raw_frac != 0) {
            return amb_float_copy_literal(out, "NaN");
        }
        return amb_float_copy_literal(out, sign ? "-Infinity" : "Infinity");
    }
    if (raw_exp == 0 && raw_frac == 0) {
        return amb_float_copy_literal(out, sign ? "-0.0" : "0.0");
    }
    char digits[24];
    size_t len = 0;
    int k = 0;
    amb_float_to_digits(raw_exp, raw_frac, digits, &len, &k);
    size_t pos = 0;
    if (sign) {
        out[pos++] = '-';
    }
    if (k < 0 || k > 7) {
        out[pos++] = digits[0];
        out[pos++] = '.';
        if (len == 1) {
            out[pos++] = '0';
        } else {
            memcpy(out + pos, digits + 1, len - 1);
            pos += len - 1;
        }
        out[pos++] = 'e';
        pos += amb_float_write_signed_int(out + pos, k - 1);
    } else if (k == 0) {
        out[pos++] = '0';
        out[pos++] = '.';
        memcpy(out + pos, digits, len);
        pos += len;
    } else if ((size_t)k >= len) {
        memcpy(out + pos, digits, len);
        pos += len;
        size_t zeros = (size_t)k - len;
        while (zeros > 0) {
            out[pos++] = '0';
            zeros--;
        }
        out[pos++] = '.';
        out[pos++] = '0';
    } else {
        memcpy(out + pos, digits, (size_t)k);
        pos += (size_t)k;
        out[pos++] = '.';
        memcpy(out + pos, digits + k, len - (size_t)k);
        pos += len - (size_t)k;
    }
    return pos;
}

/* formats a boxed double as an owned string with Haskell show notation. */
AmbVal amb_float_to_string(AmbVal value) {
    char text[32];
    size_t length = amb_format_double(amb_float_value(value), text);
    return amb_string_new(text, (uint64_t)length);
}

AmbVal amb_char_to_string(AmbVal value) {
    if (!amb_is_immediate(value) || (value & 0xffu) != 0x06u) {
        amb_fatal("expected a character");
    }
    char encoded[4];
    uint64_t count = amb_encode_utf8(amb_char_codepoint(value), encoded);
    return amb_string_new(encoded, count);
}

static bool amb_expect_bool(AmbVal value) {
    if (amb_is_immediate(value) && (value & 0xffu) == 0x02u) {
        uint16_t tag = amb_nullary_tag(value);
        if (tag == 0) {
            return false;
        }
        if (tag == 1) {
            return true;
        }
    }
    amb_fatal("expected a Bool");
    return false;
}

static uint32_t amb_expect_char(AmbVal value) {
    if (!amb_is_immediate(value) || (value & 0xffu) != 0x06u) {
        amb_fatal("expected a Char");
    }
    return amb_char_codepoint(value);
}

AmbVal amb_nat_to_int(AmbVal nat) {
    uint64_t count = 0;
    AmbVal current = nat;
    for (;;) {
        if (amb_is_immediate(current) && (current & 0xffu) == 0x02u && amb_nullary_tag(current) == 0) {
            break;
        }
        if (amb_is_heap(current) && amb_object(current)->kind == AMB_KIND_CON && amb_object(current)->tag == 1 && amb_object(current)->num_ptrs == 1) {
            if (count == UINT64_MAX) {
                amb_fatal("integer size overflow");
            }
            count++;
            current = ((const AmbCon *)current)->fields[0];
            continue;
        }
        amb_fatal("expected a Nat");
    }
    if (count <= (uint64_t)AMB_FIXNUM_MAX) {
        return amb_fixnum((int64_t)count);
    }
    uint32_t *limbs = amb_xalloc(2, sizeof(uint32_t));
    limbs[0] = (uint32_t)count;
    limbs[1] = (uint32_t)(count >> 32);
    return amb_num_finish(amb_num_make(1, limbs, 2));
}

AmbVal amb_bool_eq(AmbVal left, AmbVal right) {
    return amb_bool(amb_expect_bool(left) == amb_expect_bool(right));
}

AmbVal amb_char_eq(AmbVal left, AmbVal right) {
    return amb_bool(amb_expect_char(left) == amb_expect_char(right));
}

AmbVal amb_char_to_int(AmbVal ch) {
    return amb_fixnum((int64_t)amb_expect_char(ch));
}

/* converts an integer to a unicode scalar or the null character. negative, out-of-range, and surrogate
 * values become zero. non-integer inputs still fail. the temporary arbitrary-precision copy is freed. */
AmbVal amb_int_to_char(AmbVal value) {
    AmbNum code = amb_num_of(value);
    bool invalid = code.sign < 0 || code.len > 1 || (code.len == 1 && code.limbs[0] > 0x10ffff);
    uint32_t code_point = code.len == 0 || code.len > 1 ? 0 : code.limbs[0];
    amb_num_free(code);
    if (invalid || (code_point >= 0xd800 && code_point <= 0xdfff)) {
        return amb_char(0);
    }
    return amb_char(code_point);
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

/* a NUL-terminated copy of a path, rejecting embedded NUL bytes. */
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
