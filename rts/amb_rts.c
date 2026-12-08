#include "amb_rts.h"

#include <stdio.h>
#include <math.h>
#include <stdlib.h>

#if !defined(__GNUC__) && !defined(__clang__)
#error "amb_rts.c needs __builtin_*_overflow (GCC or clang) for checked integer arithmetic"
#endif

static uint64_t total_allocs = 0;
static uint64_t total_frees = 0;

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
    case AMB_KIND_CON: {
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
    amb_inc(argument);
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

uint16_t amb_value_tag(AmbVal value) {
    if (amb_is_immediate(value) && (value & 0xffu) == 0x02u) {
        return amb_nullary_tag(value);
    }
    if (amb_is_heap(value) && amb_object(value)->kind == AMB_KIND_CON) {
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
    return amb_con_checked(value, index)->fields[index];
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
