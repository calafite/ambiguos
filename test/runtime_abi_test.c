#include "amb_rts.h"

#include <assert.h>
#include <math.h>
#include <stdio.h>

static AmbVal add_slow(AmbPap *pap, AmbVal argument) {
    assert(pap->n_args == 1 && pap->arity == 2);
    return amb_fixnum(amb_unfixnum(pap->args[0]) + amb_unfixnum(argument));
}

static void test_layout(void) {
    assert(sizeof(AmbObj) == 8);
    assert(sizeof(AmbVal) == sizeof(void *));
    AmbVal object = amb_alloc_con(1, 1);
    assert(amb_is_heap(object));
    assert((object & 7u) == 0);
    amb_dec(object);
}

static void test_fixnums(void) {
    int64_t samples[] = {AMB_FIXNUM_MIN, AMB_FIXNUM_MAX, -1, 0, 1, 42, -42};
    for (size_t index = 0; index < sizeof samples / sizeof samples[0]; index++) {
        AmbVal value = amb_fixnum(samples[index]);
        assert(amb_is_fixnum(value));
        assert(!amb_is_heap(value));
        assert(!amb_is_immediate(value));
        assert(amb_unfixnum(value) == samples[index]);
    }
}

static void test_immediates(void) {
    uint16_t tags[] = {0, 1, 65535};
    for (size_t index = 0; index < 3; index++) {
        AmbVal value = amb_nullary(tags[index]);
        assert(amb_is_immediate(value) && !amb_is_fixnum(value) && !amb_is_heap(value));
        assert(amb_nullary_tag(value) == tags[index]);
        assert((value & 0xffu) == 0x02u);
    }
    uint32_t points[] = {0, 'a', 0x10ffff};
    for (size_t index = 0; index < 3; index++) {
        AmbVal value = amb_char(points[index]);
        assert(amb_is_immediate(value) && !amb_is_heap(value));
        assert(amb_char_codepoint(value) == points[index]);
        assert((value & 0xffu) == 0x06u);
    }
    assert(amb_char_codepoint(amb_char(0x110000)) == 0);
    assert(amb_char_codepoint(amb_char(0xffffffffu)) == 0);
    assert(AMB_ERASED_UNIT == 0x0a);
    assert(amb_is_immediate(AMB_ERASED_UNIT) && !amb_is_fixnum(AMB_ERASED_UNIT) && !amb_is_heap(AMB_ERASED_UNIT));
    assert(AMB_ERASED_UNIT != amb_nullary(0) && AMB_ERASED_UNIT != amb_char(0));
    assert(!amb_is_heap(0));
}

static void test_nullary_allocates_nothing(void) {
    uint64_t allocs = amb_total_allocs();
    uint64_t live = amb_live_objects();
    AmbVal value = amb_alloc_con(7, 0);
    assert(value == amb_nullary(7));
    amb_inc(value);
    amb_dec(value);
    assert(amb_total_allocs() == allocs && amb_live_objects() == live);
}

static void test_constructor_counting(void) {
    uint64_t live = amb_live_objects();
    AmbVal object = amb_alloc_con(3, 2);
    AmbCon *con = (AmbCon *)object;
    assert(con->hdr.rc == 1 && con->hdr.tag == 3 && con->hdr.kind == AMB_KIND_CON && con->hdr.num_ptrs == 2);
    assert(con->fields[0] == 0 && con->fields[1] == 0);
    con->fields[0] = amb_fixnum(5);
    con->fields[1] = AMB_ERASED_UNIT;
    assert(amb_live_objects() == live + 1);
    amb_inc(object);
    assert(con->hdr.rc == 2);
    amb_dec(object);
    assert(con->hdr.rc == 1 && amb_live_objects() == live + 1);
    amb_dec(object);
    assert(amb_live_objects() == live);
}

static void test_nested_ownership(void) {
    uint64_t live = amb_live_objects();
    AmbVal child = amb_alloc_con(1, 1);
    ((AmbCon *)child)->fields[0] = amb_fixnum(1);
    AmbVal parent = amb_alloc_con(2, 2);
    ((AmbCon *)parent)->fields[0] = child;
    ((AmbCon *)parent)->fields[1] = amb_nullary(0);
    assert(amb_live_objects() == live + 2);
    amb_dec(parent);
    assert(amb_live_objects() == live);
}

static void test_immortal(void) {
    uint64_t live = amb_live_objects();
    AmbVal object = amb_alloc_con(1, 1);
    AmbObj *header = (AmbObj *)object;
    header->rc = AMB_IMMORTAL_RC;
    amb_inc(object);
    amb_dec(object);
    amb_dec(object);
    assert(header->rc == AMB_IMMORTAL_RC && amb_live_objects() == live + 1);
    header->rc = 1;
    amb_dec(object);
    assert(amb_live_objects() == live);
}

static void test_pap(void) {
    uint64_t live = amb_live_objects();
    AmbVal captured = amb_alloc_con(4, 1);
    ((AmbCon *)captured)->fields[0] = amb_fixnum(0);
    AmbVal args[] = {amb_fixnum(10)};
    AmbVal pap = amb_alloc_pap(NULL, add_slow, 2, 1, args);
    AmbPap *header = (AmbPap *)pap;
    assert(header->hdr.kind == AMB_KIND_PAP && header->hdr.rc == 1 && header->hdr.tag == 0 && header->hdr.num_ptrs == 1);
    assert(header->arity == 2 && header->n_args == 1 && header->fn_clos == add_slow && header->fn_fast == NULL);
    assert(header->args[0] == amb_fixnum(10));
    assert(amb_unfixnum(amb_apply1(pap, amb_fixnum(5))) == 15);
    assert(header->hdr.rc == 1);
    amb_dec(pap);
    assert(amb_live_objects() == live + 1);

    AmbVal owned[] = {captured};
    AmbVal holding = amb_alloc_pap(NULL, add_slow, 2, 1, owned);
    assert(((AmbPap *)holding)->hdr.rc == 1 && ((AmbCon *)captured)->hdr.rc == 1);
    amb_dec(holding);
    assert(amb_live_objects() == live);
}

static void expect_int(AmbVal value, int64_t expected) {
    assert(amb_is_fixnum(value));
    assert(amb_unfixnum(value) == expected);
}

static void test_constructor_access(void) {
    uint64_t live = amb_live_objects();
    assert(amb_value_tag(amb_nullary(9)) == 9);
    assert(amb_value_tag(amb_bool(false)) == 0);
    assert(amb_value_tag(amb_bool(true)) == 1);
    AmbVal child = amb_alloc_con(5, 1);
    amb_con_set(child, 0, amb_fixnum(8));
    AmbVal parent = amb_alloc_con(6, 2);
    assert(amb_value_tag(parent) == 6);
    amb_con_set(parent, 0, child);
    amb_con_set(parent, 1, AMB_ERASED_UNIT);
    assert(amb_con_get(parent, 0) == child && amb_con_get(parent, 1) == AMB_ERASED_UNIT);
    assert(((AmbObj *)child)->rc == 1);
    expect_int(amb_con_get(child, 0), 8);
    amb_dec(parent);
    assert(amb_live_objects() == live);
}

static void test_arithmetic(void) {
    expect_int(amb_int_add(amb_fixnum(2), amb_fixnum(3)), 5);
    expect_int(amb_int_add(amb_fixnum(AMB_FIXNUM_MAX), amb_fixnum(-1)), AMB_FIXNUM_MAX - 1);
    expect_int(amb_int_add(amb_fixnum(AMB_FIXNUM_MIN), amb_fixnum(1)), AMB_FIXNUM_MIN + 1);
    expect_int(amb_int_sub(amb_fixnum(2), amb_fixnum(5)), -3);
    expect_int(amb_int_sub(amb_fixnum(AMB_FIXNUM_MIN), amb_fixnum(-1)), AMB_FIXNUM_MIN + 1);
    expect_int(amb_int_sub(amb_fixnum(-1), amb_fixnum(AMB_FIXNUM_MAX)), AMB_FIXNUM_MIN);
    expect_int(amb_int_mul(amb_fixnum(-6), amb_fixnum(7)), -42);
    expect_int(amb_int_mul(amb_fixnum(AMB_FIXNUM_MIN), amb_fixnum(1)), AMB_FIXNUM_MIN);
    expect_int(amb_int_mul(amb_fixnum(AMB_FIXNUM_MAX), amb_fixnum(0)), 0);
    expect_int(amb_int_neg(amb_fixnum(5)), -5);
    expect_int(amb_int_neg(amb_fixnum(AMB_FIXNUM_MAX)), -AMB_FIXNUM_MAX);
    expect_int(amb_int_neg(amb_fixnum(0)), 0);
}

static void test_division(void) {
    struct { int64_t a, b, quotient, remainder; } table[] = {
        {7, 3, 2, 1},   {-7, 3, -3, 2}, {7, -3, -3, -2}, {-7, -3, 2, -1},
        {6, 3, 2, 0},   {-6, 3, -2, 0}, {0, 5, 0, 0},    {1, -1, -1, 0},
        {AMB_FIXNUM_MIN, 2, AMB_FIXNUM_MIN / 2, 0},
        {AMB_FIXNUM_MAX, -1, -AMB_FIXNUM_MAX, 0},
        {AMB_FIXNUM_MIN, 1, AMB_FIXNUM_MIN, 0},
        {AMB_FIXNUM_MIN, -3, 1537228672809129301, -1},
    };
    for (size_t index = 0; index < sizeof table / sizeof table[0]; index++) {
        expect_int(amb_int_div(amb_fixnum(table[index].a), amb_fixnum(table[index].b)), table[index].quotient);
        expect_int(amb_int_mod(amb_fixnum(table[index].a), amb_fixnum(table[index].b)), table[index].remainder);
    }
    expect_int(amb_int_div(amb_fixnum(5), amb_fixnum(0)), 0);
    expect_int(amb_int_mod(amb_fixnum(5), amb_fixnum(0)), 0);
    expect_int(amb_int_div(amb_fixnum(-5), amb_fixnum(0)), 0);
    expect_int(amb_int_mod(amb_fixnum(AMB_FIXNUM_MIN), amb_fixnum(-1)), 0);
}

static void test_power(void) {
    expect_int(amb_int_pow(amb_fixnum(2), amb_fixnum(10)), 1024);
    expect_int(amb_int_pow(amb_fixnum(-2), amb_fixnum(3)), -8);
    expect_int(amb_int_pow(amb_fixnum(-2), amb_fixnum(4)), 16);
    expect_int(amb_int_pow(amb_fixnum(0), amb_fixnum(0)), 1);
    expect_int(amb_int_pow(amb_fixnum(0), amb_fixnum(5)), 0);
    expect_int(amb_int_pow(amb_fixnum(7), amb_fixnum(0)), 1);
    expect_int(amb_int_pow(amb_fixnum(7), amb_fixnum(-1)), 0);
    expect_int(amb_int_pow(amb_fixnum(0), amb_fixnum(-3)), 0);
    expect_int(amb_int_pow(amb_fixnum(1), amb_fixnum(1000000)), 1);
    expect_int(amb_int_pow(amb_fixnum(-1), amb_fixnum(1000001)), -1);
    expect_int(amb_int_pow(amb_fixnum(2), amb_fixnum(61)), (int64_t)1 << 61);
    expect_int(amb_int_pow(amb_fixnum(-2), amb_fixnum(61)), -((int64_t)1 << 61));
}

static void test_comparisons(void) {
    AmbVal low = amb_fixnum(-3);
    AmbVal high = amb_fixnum(4);
    assert(amb_int_eq(low, low) == amb_bool(true) && amb_int_eq(low, high) == amb_bool(false));
    assert(amb_int_ne(low, high) == amb_bool(true) && amb_int_ne(low, low) == amb_bool(false));
    assert(amb_int_lt(low, high) == amb_bool(true) && amb_int_lt(high, low) == amb_bool(false) && amb_int_lt(low, low) == amb_bool(false));
    assert(amb_int_le(low, high) == amb_bool(true) && amb_int_le(low, low) == amb_bool(true) && amb_int_le(high, low) == amb_bool(false));
    assert(amb_int_gt(high, low) == amb_bool(true) && amb_int_gt(low, low) == amb_bool(false));
    assert(amb_int_ge(high, low) == amb_bool(true) && amb_int_ge(low, low) == amb_bool(true) && amb_int_ge(low, high) == amb_bool(false));
    assert(amb_int_lt(amb_fixnum(AMB_FIXNUM_MIN), amb_fixnum(AMB_FIXNUM_MAX)) == amb_bool(true));
}

static void expect_float(AmbVal value, double expected) {
    double actual = amb_float_value(value);
    assert(fabs(actual - expected) < 1e-12);
    amb_dec(value);
}

static void test_floats(void) {
    uint64_t live = amb_live_objects();
    AmbVal one = amb_float_new(1.5);
    AmbVal two = amb_float_new(2.0);
    assert(amb_is_heap(one) && ((AmbObj *)one)->kind == AMB_KIND_FLOAT && ((AmbObj *)one)->rc == 1);
    assert(amb_live_objects() == live + 2);
    expect_float(amb_float_add(one, two), 3.5);
    expect_float(amb_float_sub(one, two), -0.5);
    expect_float(amb_float_mul(one, two), 3.0);
    expect_float(amb_float_div(one, two), 0.75);
    expect_float(amb_float_neg(one), -1.5);
    AmbVal zero = amb_float_new(0.0);
    AmbVal negative_zero = amb_float_neg(zero);
    assert(signbit(amb_float_value(negative_zero)) && amb_float_value(negative_zero) == 0.0);
    AmbVal infinite = amb_float_div(one, zero);
    assert(isinf(amb_float_value(infinite)) && amb_float_value(infinite) > 0);
    AmbVal not_a_number = amb_float_div(zero, zero);
    assert(isnan(amb_float_value(not_a_number)));
    assert(amb_float_eq(not_a_number, not_a_number) == amb_bool(false));
    assert(amb_float_lt(not_a_number, one) == amb_bool(false) && amb_float_le(not_a_number, one) == amb_bool(false));
    assert(amb_float_gt(not_a_number, one) == amb_bool(false) && amb_float_ge(not_a_number, one) == amb_bool(false));
    assert(amb_float_eq(zero, negative_zero) == amb_bool(true));
    assert(amb_float_lt(one, two) == amb_bool(true) && amb_float_le(two, two) == amb_bool(true));
    assert(amb_float_gt(two, one) == amb_bool(true) && amb_float_ge(one, two) == amb_bool(false));
    AmbVal four = amb_float_new(4.0);
    expect_float(amb_float_sqrt(four), 2.0);
    expect_float(amb_float_sin(zero), 0.0);
    expect_float(amb_float_cos(zero), 1.0);
    expect_float(amb_float_exp(zero), 1.0);
    AmbVal exponential = amb_float_exp(one);
    expect_float(amb_float_log(exponential), 1.5);
    amb_dec(exponential);
    expect_float(amb_int_to_float(amb_fixnum(-7)), -7.0);

    double rounding[] = {2.5, 3.5, -2.5, -3.5, 2.4, 2.6, -0.4};
    int64_t rounded[] = {2, 4, -2, -4, 2, 3, 0};
    int64_t truncated[] = {2, 3, -2, -3, 2, 2, 0};
    for (size_t index = 0; index < 7; index++) {
        AmbVal number = amb_float_new(rounding[index]);
        assert(amb_unfixnum(amb_float_to_int(number)) == rounded[index]);
        assert(amb_unfixnum(amb_float_truncate(number)) == truncated[index]);
        amb_dec(number);
    }
    assert(amb_float_to_int(infinite) == amb_fixnum(0) && amb_float_truncate(infinite) == amb_fixnum(0));
    assert(amb_float_to_int(not_a_number) == amb_fixnum(0) && amb_float_truncate(not_a_number) == amb_fixnum(0));

    amb_dec(one);
    amb_dec(two);
    amb_dec(zero);
    amb_dec(negative_zero);
    amb_dec(infinite);
    amb_dec(not_a_number);
    amb_dec(four);
    assert(amb_live_objects() == live);
}

static AmbVal sum3_slow(AmbPap *pap, AmbVal argument) {
    if (amb_pap_count(pap) == 2) {
        return amb_fixnum(amb_unfixnum(amb_pap_arg(pap, 0)) + amb_unfixnum(amb_pap_arg(pap, 1)) + amb_unfixnum(argument));
    }
    return amb_pap_extend(pap, argument);
}

static void test_pap_extension(int free_original_first) {
    uint64_t live = amb_live_objects();
    AmbVal heap = amb_alloc_con(2, 1);
    amb_con_set(heap, 0, amb_fixnum(4));
    AmbVal captures[] = {amb_fixnum(1)};
    AmbVal original = amb_alloc_pap(NULL, sum3_slow, 3, 1, captures);
    AmbPap *pap = (AmbPap *)original;
    assert(amb_pap_count(pap) == 1 && amb_pap_arg(pap, 0) == amb_fixnum(1));

    amb_inc(heap);
    AmbVal heap_capture[] = {heap};
    AmbVal holding = amb_alloc_pap(NULL, sum3_slow, 3, 1, heap_capture);
    AmbVal extended_heap = amb_apply1(holding, amb_fixnum(5));
    assert(((AmbObj *)heap)->rc == 3);
    assert(amb_pap_count((AmbPap *)extended_heap) == 2 && amb_pap_arg((AmbPap *)extended_heap, 0) == heap);

    AmbVal extended = amb_apply1(original, amb_fixnum(2));
    assert(extended != original && amb_pap_count((AmbPap *)extended) == 2);
    assert(amb_pap_count(pap) == 1);
    assert(amb_pap_arg((AmbPap *)extended, 0) == amb_fixnum(1) && amb_pap_arg((AmbPap *)extended, 1) == amb_fixnum(2));
    assert(amb_unfixnum(amb_apply1(extended, amb_fixnum(3))) == 6);

    if (free_original_first) {
        amb_dec(original);
        amb_dec(extended);
        amb_dec(holding);
        amb_dec(extended_heap);
    } else {
        amb_dec(extended_heap);
        amb_dec(holding);
        amb_dec(extended);
        amb_dec(original);
    }
    assert(amb_live_objects() == live + 1);
    assert(((AmbObj *)heap)->rc == 1);
    amb_dec(heap);
    assert(amb_live_objects() == live);
}

int main(void) {
    test_layout();
    test_fixnums();
    test_immediates();
    test_nullary_allocates_nothing();
    test_constructor_counting();
    test_nested_ownership();
    test_immortal();
    test_pap();
    test_constructor_access();
    test_arithmetic();
    test_division();
    test_power();
    test_comparisons();
    test_floats();
    test_pap_extension(1);
    test_pap_extension(0);
    assert(amb_live_objects() == 0);
    assert(amb_total_allocs() == amb_total_frees());
    printf("allocs=%llu frees=%llu live=%llu\n", (unsigned long long)amb_total_allocs(), (unsigned long long)amb_total_frees(), (unsigned long long)amb_live_objects());
    return 0;
}
