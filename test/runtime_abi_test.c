/*
 * author: Walter Linhares
 * created: 2026-12-08
 * modified: 2026-12-27
 */
#include "amb_rts.h"

#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* adds the saved first argument to one final argument for the pap tests. */
static AmbVal add_slow(AmbPap *pap, AmbVal argument) {
    assert(pap->n_args == 1 && pap->arity == 2);
    return amb_fixnum(amb_unfixnum(pap->args[0]) + amb_unfixnum(argument));
}

/* checks the tagged value layout and releases its allocated constructor. */
static void test_layout(void) {
    assert(sizeof(AmbObj) == 8);
    assert(sizeof(AmbVal) == sizeof(void *));
    AmbVal object = amb_alloc_con(1, 1);
    assert(amb_is_heap(object));
    assert((object & 7u) == 0);
    amb_dec(object);
}

/* checks the immediate representation across the fixnum boundary values. */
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

/* checks the immediate tags for constructors and valid characters. */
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

/* checks that nullary constructors do not allocate heap objects. */
static void test_nullary_allocates_nothing(void) {
    uint64_t allocs = amb_total_allocs();
    uint64_t live = amb_live_objects();
    AmbVal value = amb_alloc_con(7, 0);
    assert(value == amb_nullary(7));
    amb_inc(value);
    amb_dec(value);
    assert(amb_total_allocs() == allocs && amb_live_objects() == live);
}

/* checks constructor allocation counts and reference ownership. */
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

/* checks that nested values release their owned children exactly once. */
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

/* checks the lifetime rules for immortal runtime values. */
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

/* checks partial application, extension, and result ownership. */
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

/* checks an integer result and releases its owned value. */
static void expect_int(AmbVal value, int64_t expected) {
    assert(amb_is_fixnum(value));
    assert(amb_unfixnum(value) == expected);
}

/* checks constructor field access and rejects invalid access. */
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
    AmbVal projected = amb_con_get(parent, 0);
    assert(projected == child && ((AmbObj *)child)->rc == 2);
    amb_dec(projected);
    assert(((AmbObj *)child)->rc == 1);
    assert(amb_con_get(parent, 1) == AMB_ERASED_UNIT);
    expect_int(amb_con_get(child, 0), 8);
    amb_dec(parent);
    assert(amb_live_objects() == live);
}

/* checks basic integer arithmetic and result ownership. */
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

/* checks quotient and remainder results for small and large signed integers. */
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
    expect_int(amb_int_mod(amb_fixnum(5), amb_fixnum(0)), 5);
    expect_int(amb_int_div(amb_fixnum(-5), amb_fixnum(0)), 0);
    expect_int(amb_int_mod(amb_fixnum(-5), amb_fixnum(0)), -5);
    expect_int(amb_int_mod(amb_fixnum(AMB_FIXNUM_MIN), amb_fixnum(-1)), 0);
    AmbVal large = amb_int_pow(amb_fixnum(2), amb_fixnum(100));
    expect_int(amb_int_div(large, amb_fixnum(0)), 0);
    AmbVal large_remainder = amb_int_mod(large, amb_fixnum(0));
    assert(amb_int_eq(large_remainder, large) == amb_bool(true));
    amb_dec(large_remainder);
    amb_dec(large);
}

/* checks integer powers, including zero and negative exponents. */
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

/* checks integer and scalar comparison results. */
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

/* checks a float result and releases its owned value. */
static void expect_float(AmbVal value, double expected) {
    double actual = amb_float_value(value);
    assert(fabs(actual - expected) < 1e-12);
    amb_dec(value);
}

/* checks floating operations and conversions at their boundaries. */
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
    assert(amb_float_pattern_eq(zero, zero) == amb_bool(true));
    assert(amb_float_pattern_eq(zero, negative_zero) == amb_bool(false));
    assert(amb_float_pattern_eq(not_a_number, not_a_number) == amb_bool(false));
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
    AmbVal negative_infinite = amb_float_neg(infinite);
    assert(isinf(amb_float_value(negative_infinite)) && amb_float_value(negative_infinite) < 0);
    assert(amb_float_to_int(negative_infinite) == amb_fixnum(0) && amb_float_truncate(negative_infinite) == amb_fixnum(0));
    assert(amb_float_to_int(not_a_number) == amb_fixnum(0) && amb_float_truncate(not_a_number) == amb_fixnum(0));

    amb_dec(one);
    amb_dec(two);
    amb_dec(zero);
    amb_dec(negative_zero);
    amb_dec(infinite);
    amb_dec(negative_infinite);
    amb_dec(not_a_number);
    amb_dec(four);
    assert(amb_live_objects() == live);
}

/* creates an owned runtime text from a null-terminated literal. */
static AmbVal text(const char *literal) {
    return amb_string_new(literal, (uint64_t)strlen(literal));
}

/* checks a text result and releases its owned value. */
static void expect_text(AmbVal value, const char *expected) {
    assert(amb_string_byte_len(value) == strlen(expected));
    assert(memcmp(amb_string_data(value), expected, strlen(expected)) == 0);
    amb_dec(value);
}

/* builds an owned list of characters from code points. */
static AmbVal char_list(const uint32_t *points, size_t count) {
    AmbVal list = amb_nullary(0);
    for (size_t index = count; index > 0; index--) {
        AmbVal cell = amb_alloc_con(1, 2);
        amb_con_set(cell, 0, amb_char(points[index - 1]));
        amb_con_set(cell, 1, list);
        list = cell;
    }
    return list;
}

/* checks string operations and their list-compatible behavior. */
static void test_strings(void) {
    uint64_t live = amb_live_objects();
    uint64_t allocs = amb_total_allocs();
    assert(amb_string_new("", 0) == amb_nullary(0));
    assert(amb_total_allocs() == allocs);

    AmbVal ascii = text("hello");
    AmbVal multibyte = text("h\xc3\xa9llo");
    AmbVal emoji = text("a\xf0\x9f\x98\x80z");
    assert(((AmbObj *)ascii)->kind == AMB_KIND_STRING && ((AmbObj *)ascii)->tag == 1 && ((AmbObj *)ascii)->rc == 1);
    assert(amb_string_byte_len(multibyte) == 6 && amb_string_byte_len(emoji) == 6);
    assert(amb_string_length(ascii) == amb_fixnum(5));
    assert(amb_string_length(multibyte) == amb_fixnum(5));
    assert(amb_string_length(emoji) == amb_fixnum(3));
    assert(amb_string_length(amb_nullary(0)) == amb_fixnum(0));
    assert(amb_value_tag(ascii) == 1 && amb_value_tag(amb_nullary(0)) == 0);

    AmbVal invalid = amb_string_new("a\xff\xc3(", 4);
    assert(amb_string_length(invalid) == amb_fixnum(4));
    AmbVal bad_head = amb_string_index(invalid, amb_fixnum(1));
    assert(amb_char_codepoint(amb_con_get(bad_head, 0)) == 0xFFFD);
    amb_dec(bad_head);
    amb_dec(invalid);
    AmbVal truncated = amb_string_new("\xf0\x9f", 2);
    assert(amb_string_length(truncated) == amb_fixnum(2));
    amb_dec(truncated);

    AmbVal joined = amb_string_append(ascii, emoji);
    expect_text(amb_string_append(ascii, amb_nullary(0)), "hello");
    assert(amb_string_length(joined) == amb_fixnum(8));
    expect_text(joined, "helloa\xf0\x9f\x98\x80z");
    assert(amb_string_eq(ascii, ascii) == amb_bool(true));
    AmbVal other = text("hello");
    assert(amb_string_eq(ascii, other) == amb_bool(true) && amb_string_eq(ascii, multibyte) == amb_bool(false));
    assert(amb_string_eq(amb_nullary(0), amb_nullary(0)) == amb_bool(true) && amb_string_eq(ascii, amb_nullary(0)) == amb_bool(false));
    amb_dec(other);

    AmbVal found = amb_string_index(emoji, amb_fixnum(1));
    assert(amb_value_tag(found) == 1 && amb_char_codepoint(amb_con_get(found, 0)) == 0x1F600);
    amb_dec(found);
    assert(amb_string_index(emoji, amb_fixnum(3)) == amb_nullary(0));
    assert(amb_string_index(emoji, amb_fixnum(-1)) == amb_nullary(0));
    assert(amb_string_index(amb_nullary(0), amb_fixnum(0)) == amb_nullary(0));

    /* slices share the root and keep it alive */
    AmbVal tail = amb_string_slice(emoji, amb_fixnum(1));
    assert(((AmbObj *)emoji)->rc == 2 && ((AmbString *)tail)->owner == (AmbObj *)emoji);
    assert(amb_string_length(tail) == amb_fixnum(2) && amb_string_byte_len(tail) == 5);
    AmbVal deeper = amb_string_slice(tail, amb_fixnum(1));
    assert(((AmbString *)deeper)->owner == (AmbObj *)emoji && ((AmbObj *)emoji)->rc == 3);
    expect_text(amb_string_slice(deeper, amb_fixnum(0)), "z");
    assert(amb_string_slice(deeper, amb_fixnum(1)) == amb_nullary(0));
    assert(amb_string_slice(emoji, amb_fixnum(3)) == amb_nullary(0));
    assert(amb_string_slice(emoji, amb_fixnum(99)) == amb_nullary(0));
    AmbVal whole = amb_string_slice(emoji, amb_fixnum(-4));
    assert(amb_string_eq(whole, emoji) == amb_bool(true));
    amb_dec(whole);
    amb_dec(emoji);
    assert(((AmbObj *)tail)->rc == 1 && amb_string_length(tail) == amb_fixnum(2));
    amb_dec(tail);
    expect_text(deeper, "z");

    /* generic constructor access */
    AmbVal head_tail = text("xyz");
    assert(amb_char_codepoint(amb_con_get(head_tail, 0)) == 'x');
    AmbVal rest = amb_con_get(head_tail, 1);
    assert(amb_value_tag(rest) == 1 && amb_char_codepoint(amb_con_get(rest, 0)) == 'y');
    AmbVal last = amb_con_get(rest, 1);
    AmbVal end = amb_con_get(last, 1);
    assert(end == amb_nullary(0));
    amb_dec(last);
    amb_dec(rest);
    amb_dec(head_tail);

    /* packed <-> list */
    AmbVal listed = amb_string_to_list(multibyte);
    assert(amb_value_tag(listed) == 1 && amb_char_codepoint(amb_con_get(listed, 0)) == 'h');
    assert(amb_string_length(listed) == amb_fixnum(5));
    assert(amb_string_eq(listed, multibyte) == amb_bool(true));
    AmbVal packed = amb_list_to_string(listed);
    assert(amb_string_eq(packed, multibyte) == amb_bool(true) && ((AmbObj *)packed)->kind == AMB_KIND_STRING);
    amb_dec(packed);
    expect_text(amb_string_append(listed, ascii), "h\xc3\xa9llohello");
    AmbVal sliced = amb_string_slice(listed, amb_fixnum(2));
    expect_text(sliced, "llo");
    AmbVal indexed = amb_string_index(listed, amb_fixnum(1));
    assert(amb_char_codepoint(amb_con_get(indexed, 0)) == 0xE9);
    amb_dec(indexed);
    amb_dec(listed);
    assert(amb_string_to_list(amb_nullary(0)) == amb_nullary(0));
    assert(amb_list_to_string(amb_nullary(0)) == amb_nullary(0));
    uint32_t points[] = {'o', 0x1F600, 'k'};
    AmbVal handmade = char_list(points, 3);
    assert(amb_string_length(handmade) == amb_fixnum(3));
    AmbVal handmade_text = amb_list_to_string(handmade);
    assert(amb_string_byte_len(handmade_text) == 6);
    amb_dec(handmade_text);
    amb_dec(handmade);
    AmbVal string_tailed = amb_alloc_con(1, 2);
    amb_con_set(string_tailed, 0, amb_char('a'));
    amb_con_set(string_tailed, 1, text("bc"));
    expect_text(amb_list_to_string(string_tailed), "abc");
    amb_dec(string_tailed);

    /* formatting */
    expect_text(amb_int_to_string(amb_fixnum(-42)), "-42");
    expect_text(amb_int_to_string(amb_fixnum(0)), "0");
    expect_text(amb_char_to_string(amb_char(0x20AC)), "\xe2\x82\xac");
    AmbVal two_and_half = amb_float_new(2.5);
    AmbVal three = amb_float_new(3.0);
    AmbVal zero = amb_float_new(0.0);
    AmbVal infinite = amb_float_div(three, zero);
    expect_text(amb_float_to_string(two_and_half), "2.5");
    expect_text(amb_float_to_string(three), "3.0");
    expect_text(amb_float_to_string(infinite), "Infinity");
    amb_dec(two_and_half);
    amb_dec(three);
    amb_dec(zero);
    amb_dec(infinite);

    amb_dec(ascii);
    amb_dec(multibyte);
    (void)live;
}

/* returns unit after checking the suspended action argument. */
static AmbVal unit_action_slow(AmbPap *pap, AmbVal argument) {
    (void)pap;
    (void)argument;
    return amb_nullary(0);
}

/* supplies the entry point used by the runtime action runner. */
static AmbVal unit_action_entry(void) {
    return amb_alloc_pap(NULL, unit_action_slow, 1, 0, NULL);
}

/* checks the runtime action protocol and its output effects. */
static void test_effects(void) {
    const char *path = "/tmp/ambiguos-rts-io-roundtrip.bin";
    const char *input = "/tmp/ambiguos-rts-io-input.txt";
    AmbVal name = text(path);

    AmbVal unicode = text("h\xc3\xa9llo \xf0\x9f\x98\x80\r\n");
    amb_dec(amb_io_writefile(name, unicode, AMB_ERASED_UNIT));
    AmbVal back = amb_io_readfile(name, AMB_ERASED_UNIT);
    assert(amb_string_eq(back, unicode) == amb_bool(true));
    amb_dec(back);
    amb_dec(unicode);

    AmbVal embedded = amb_string_new("a\0b\n", 4);
    amb_dec(amb_io_writefile(name, embedded, AMB_ERASED_UNIT));
    back = amb_io_readfile(name, AMB_ERASED_UNIT);
    assert(amb_string_byte_len(back) == 4 && memcmp(amb_string_data(back), "a\0b\n", 4) == 0);
    amb_dec(back);
    amb_dec(embedded);

    assert(amb_io_writefile(name, amb_nullary(0), AMB_ERASED_UNIT) == amb_nullary(0));
    back = amb_io_readfile(name, AMB_ERASED_UNIT);
    assert(back == amb_nullary(0));

    uint32_t points[] = {'o', 0x1F600};
    AmbVal listed = char_list(points, 2);
    amb_dec(amb_io_writefile(name, listed, AMB_ERASED_UNIT));
    amb_dec(listed);
    back = amb_io_readfile(name, AMB_ERASED_UNIT);
    expect_text(back, "o\xf0\x9f\x98\x80");
    amb_dec(name);
    assert(remove(path) == 0);

    AmbVal input_name = text(input);
    AmbVal lines = text("line one\r\nsecond\nlast");
    amb_dec(amb_io_writefile(input_name, lines, AMB_ERASED_UNIT));
    amb_dec(lines);
    assert(freopen(input, "rb", stdin) != NULL);
    expect_text(amb_io_getline(AMB_ERASED_UNIT), "line one");
    expect_text(amb_io_getline(AMB_ERASED_UNIT), "second");
    expect_text(amb_io_getline(AMB_ERASED_UNIT), "last");
    assert(amb_io_getline(AMB_ERASED_UNIT) == amb_nullary(0));
    amb_dec(input_name);
    assert(remove(input) == 0);
}

/* checks that reset reuses storage without retaining live objects. */
static void test_reset_reuse(void) {
    int share = getenv("AMB_RTS_FORCE_SHARE") != NULL;
    uint64_t live = amb_live_objects();
    uint64_t hits = amb_reuse_hits();
    uint64_t misses = amb_reuse_misses();

    /* unique two-field constructor */
    AmbVal child = amb_alloc_con(1, 1);
    amb_con_set(child, 0, amb_fixnum(1));
    AmbVal parent = amb_alloc_con(2, 2);
    amb_con_set(parent, 0, child);
    amb_con_set(parent, 1, amb_fixnum(9));
    assert(amb_live_objects() == live + 2);
    uint64_t allocs = amb_total_allocs();
    AmbVal token = amb_reset(parent, 2);
    if (share) {
        assert(token == 0 && amb_live_objects() == live);
        AmbVal fresh = amb_reuse(token, 5, 2);
        assert(amb_total_allocs() == allocs + 1 && amb_is_heap(fresh));
        amb_con_set(fresh, 0, amb_fixnum(1));
        amb_con_set(fresh, 1, amb_fixnum(2));
        amb_dec(fresh);
    } else {
        assert(token == parent && ((AmbObj *)token)->kind == AMB_KIND_REUSE);
        assert(amb_live_objects() == live + 1);
        assert(((AmbCon *)token)->fields[0] == AMB_ERASED_UNIT && ((AmbCon *)token)->fields[1] == AMB_ERASED_UNIT);
        AmbVal reused = amb_reuse(token, 5, 2);
        assert(reused == parent && ((AmbObj *)reused)->kind == AMB_KIND_CON && amb_value_tag(reused) == 5 && amb_total_allocs() == allocs);
        amb_con_set(reused, 0, amb_fixnum(3));
        amb_con_set(reused, 1, amb_fixnum(4));
        amb_dec(reused);
    }
    assert(amb_live_objects() == live);

    /* shared: the reset consumes one reference only */
    AmbVal shared = amb_alloc_con(1, 1);
    amb_con_set(shared, 0, amb_fixnum(7));
    amb_inc(shared);
    assert(amb_reset(shared, 1) == 0);
    assert(((AmbObj *)shared)->rc == 1 && amb_con_get(shared, 0) == amb_fixnum(7));
    AmbVal allocated = amb_reuse(0, 3, 1);
    assert(allocated != shared && amb_value_tag(allocated) == 3);
    amb_dec(allocated);
    amb_dec(shared);
    assert(amb_live_objects() == live);

    /* too small, immediates and non-constructors miss safely */
    AmbVal small = amb_alloc_con(1, 1);
    assert(amb_reset(small, 2) == 0 && amb_live_objects() == live);
    assert(amb_reset(amb_fixnum(3), 0) == 0 && amb_reset(amb_nullary(1), 0) == 0 && amb_reset(0, 0) == 0);
    assert(amb_reset(text("abc"), 0) == 0 && amb_reset(amb_float_new(1.5), 0) == 0);
    assert(amb_live_objects() == live);

    /* zero fields release the token and return the immediate */
    AmbVal block = amb_alloc_con(2, 2);
    amb_con_set(block, 0, amb_fixnum(1));
    amb_con_set(block, 1, amb_fixnum(2));
    AmbVal released = amb_reuse(amb_reset(block, 1), 4, 0);
    assert(released == amb_nullary(4) && amb_live_objects() == live);

    assert(amb_reuse_hits() - hits == (share ? 0u : 2u));
    assert(amb_reuse_misses() - misses == (share ? 9u : 7u));
}

/* parses a decimal integer and returns its owned runtime value. */
static AmbVal decimal(const char *digits) {
    return amb_int_from_decimal(digits, (uint64_t)strlen(digits));
}

/* checks a big integer result and releases its owned value. */
static void expect_integer(AmbVal value, const char *expected) {
    AmbVal text_value = amb_int_to_string(value);
    expect_text(text_value, expected);
    amb_dec(value);
}

/* checks arbitrary-precision arithmetic and signed division results. */
static void test_big_integers(void) {
    uint64_t live = amb_live_objects();
    const char *minimum = "-4611686018427387904";
    const char *maximum = "4611686018427387903";

    AmbVal zero = decimal("0");
    assert(zero == amb_fixnum(0) && decimal("-0") == amb_fixnum(0) && decimal("0000") == amb_fixnum(0) && decimal("-007") == amb_fixnum(-7));
    assert(decimal(maximum) == amb_fixnum(AMB_FIXNUM_MAX) && decimal(minimum) == amb_fixnum(AMB_FIXNUM_MIN));
    AmbVal above = decimal("4611686018427387904");
    AmbVal below = decimal("-4611686018427387905");
    assert(((AmbObj *)above)->kind == AMB_KIND_BIGINT && ((AmbObj *)below)->kind == AMB_KIND_BIGINT);
    assert(((AmbBigInt *)above)->sign == 1 && ((AmbBigInt *)below)->sign == -1);
    amb_dec(above);
    amb_dec(below);
    assert(amb_live_objects() == live);

    expect_integer(amb_int_add(amb_fixnum(AMB_FIXNUM_MAX), amb_fixnum(1)), "4611686018427387904");
    expect_integer(amb_int_sub(amb_fixnum(AMB_FIXNUM_MIN), amb_fixnum(1)), "-4611686018427387905");
    expect_integer(amb_int_neg(amb_fixnum(AMB_FIXNUM_MIN)), "4611686018427387904");
    expect_integer(amb_int_mul(amb_fixnum(AMB_FIXNUM_MAX), amb_fixnum(AMB_FIXNUM_MAX)), "21267647932558653957237540927630737409");
    AmbVal two = amb_fixnum(2);
    expect_integer(amb_int_pow(two, amb_fixnum(200)), "1606938044258990275541962092341162602522202993782792835301376");
    expect_integer(amb_int_pow(amb_fixnum(-3), amb_fixnum(3)), "-27");
    expect_integer(amb_int_pow(amb_fixnum(10), amb_fixnum(-1)), "0");
    expect_integer(amb_int_pow(amb_fixnum(0), amb_fixnum(0)), "1");
    AmbVal odd_exponent = decimal("100000000000000000001");
    expect_integer(amb_int_pow(amb_fixnum(-1), odd_exponent), "-1");
    expect_integer(amb_int_pow(amb_fixnum(1), odd_exponent), "1");
    expect_integer(amb_int_pow(amb_fixnum(0), odd_exponent), "0");
    AmbVal even_exponent = decimal("100000000000000000000");
    expect_integer(amb_int_pow(amb_fixnum(-1), even_exponent), "1");
    amb_dec(even_exponent);
    amb_dec(odd_exponent);
    assert(amb_live_objects() == live);

    /* cancellation canonicalizes to a fixnum */
    AmbVal big = decimal("4611686018427387904");
    AmbVal back = amb_int_sub(big, amb_fixnum(1));
    assert(back == amb_fixnum(AMB_FIXNUM_MAX));
    AmbVal other = decimal("4611686018427387904");
    AmbVal cancelled = amb_int_sub(big, other);
    assert(cancelled == amb_fixnum(0));
    amb_dec(other);
    AmbVal huge = decimal("100000000000000000000000000000000000000000000000000000000000000000000000000000001");
    AmbVal huge_copy = decimal("100000000000000000000000000000000000000000000000000000000000000000000000000000001");
    assert(amb_int_eq(huge, huge_copy) == amb_bool(true) && amb_int_ne(huge, huge_copy) == amb_bool(false));
    assert(amb_int_sub(huge, huge_copy) == amb_fixnum(0));
    assert(amb_int_lt(big, amb_fixnum(AMB_FIXNUM_MAX)) == amb_bool(false) && amb_int_gt(big, amb_fixnum(AMB_FIXNUM_MAX)) == amb_bool(true));
    assert(amb_int_lt(amb_fixnum(AMB_FIXNUM_MIN), big) == amb_bool(true) && amb_int_le(big, big) == amb_bool(true) && amb_int_ge(big, huge) == amb_bool(false));
    AmbVal negative_huge = amb_int_neg(huge);
    assert(amb_int_lt(negative_huge, amb_fixnum(AMB_FIXNUM_MIN)) == amb_bool(true) && amb_int_gt(negative_huge, huge) == amb_bool(false));
    amb_dec(negative_huge);
    amb_dec(huge_copy);
    amb_dec(big);
    assert(amb_live_objects() == live + 1);
    amb_dec(huge);
    assert(amb_live_objects() == live);

    /* floored division with every sign combination */
    AmbVal dividend = decimal("-100000000000000000000000000000000000000000000000000000000000000000000000000000000");
    AmbVal negative_dividend = amb_int_neg(dividend);
    AmbVal divisor = decimal("300000000000000000007");
    AmbVal negative_divisor = amb_int_neg(divisor);
    expect_integer(amb_int_div(dividend, divisor), "-333333333333333333325555555555555555555737037037037037037033");
    expect_integer(amb_int_mod(dividend, divisor), "59259259259259259231");
    expect_integer(amb_int_div(negative_dividend, divisor), "333333333333333333325555555555555555555737037037037037037032");
    expect_integer(amb_int_mod(negative_dividend, divisor), "240740740740740740776");
    expect_integer(amb_int_div(dividend, negative_divisor), "333333333333333333325555555555555555555737037037037037037032");
    expect_integer(amb_int_mod(dividend, negative_divisor), "-240740740740740740776");
    expect_integer(amb_int_div(negative_dividend, negative_divisor), "-333333333333333333325555555555555555555737037037037037037033");
    expect_integer(amb_int_mod(negative_dividend, negative_divisor), "-59259259259259259231");
    assert(amb_int_div(dividend, amb_fixnum(0)) == amb_fixnum(0));
    expect_integer(amb_int_mod(dividend, amb_fixnum(0)), "-100000000000000000000000000000000000000000000000000000000000000000000000000000000");
    assert(amb_int_div(amb_fixnum(-7), amb_fixnum(0)) == amb_fixnum(0));
    assert(amb_int_mod(amb_fixnum(-7), amb_fixnum(0)) == amb_fixnum(-7));
    AmbVal power = amb_int_pow(two, amb_fixnum(200));
    AmbVal half = amb_int_pow(two, amb_fixnum(100));
    expect_integer(amb_int_div(power, half), "1267650600228229401496703205376");
    assert(amb_int_mod(power, half) == amb_fixnum(0));
    expect_integer(amb_int_div(amb_fixnum(AMB_FIXNUM_MIN), amb_fixnum(-1)), "4611686018427387904");
    expect_integer(amb_int_div(power, amb_fixnum(-7)), "-229562577751284325077423156048737514646028999111827547900197");
    amb_dec(power);
    amb_dec(half);
    amb_dec(dividend);
    amb_dec(negative_dividend);
    amb_dec(divisor);
    amb_dec(negative_divisor);
    assert(amb_live_objects() == live);

    /* floats */
    AmbVal hundred = amb_int_pow(two, amb_fixnum(100));
    AmbVal as_float = amb_int_to_float(hundred);
    assert(amb_float_value(as_float) == ldexp(1.0, 100));
    expect_integer(amb_float_to_int(as_float), "1267650600228229401496703205376");
    expect_integer(amb_float_truncate(as_float), "1267650600228229401496703205376");
    amb_dec(as_float);
    amb_dec(hundred);
    AmbVal negative_power = amb_float_new(-ldexp(1.0, 100));
    expect_integer(amb_float_to_int(negative_power), "-1267650600228229401496703205376");
    amb_dec(negative_power);
    AmbVal million = amb_float_new(1e30);
    expect_integer(amb_float_truncate(million), "1000000000000000019884624838656");
    amb_dec(million);
    AmbVal fraction = amb_float_new(4611686018427387904.5);
    expect_integer(amb_float_to_int(fraction), "4611686018427387904");
    amb_dec(fraction);
    AmbVal zero_float = amb_float_new(0.0);
    AmbVal one_float = amb_float_new(1.0);
    AmbVal infinity = amb_float_div(one_float, zero_float);
    assert(amb_float_to_int(infinity) == amb_fixnum(0) && amb_float_truncate(infinity) == amb_fixnum(0));
    AmbVal not_a_number = amb_float_div(zero_float, zero_float);
    assert(amb_float_to_int(not_a_number) == amb_fixnum(0) && amb_float_truncate(not_a_number) == amb_fixnum(0));
    amb_dec(infinity);
    amb_dec(not_a_number);
    amb_dec(zero_float);
    amb_dec(one_float);
    assert(amb_live_objects() == live);
}

/* checks multi-limb arithmetic against fixed decimal oracle values. */
static void test_multi_limb_oracles(void) {
    static const char *const table[][7] = {
        {"123456789012345678901234567890123456789", "987654321098765432109876543210987654321",
         "1111111110111111111011111111101111111110", "-864197532086419753208641975320864197532",
         "121932631137021795226185032733866788594487120865336229233322374638011112635269", "0",
         "123456789012345678901234567890123456789"},
        {"-99999999999999999999999999999999999999", "123456789123456789123456789",
         "-99999999999876543210876543210876543210", "-100000000000123456789123456789123456788",
         "-12345678912345678912345678899999999999876543210876543210876543211", "-810000006562",
         "123449418123449318123449419"},
        {"170141183460469231731687303715884105727", "-39614081257132168796771987513",
         "170141183420855150474555134919112118214", "170141183500083312988819472512656093240",
         "-6739986666787659948666755872147817487862337752057775324068415786951", "-4294967296",
         "-53021371269121"},
        {"-314159265358979323846264338327950288419716939937510", "271828182845904523536028747135266249775724709369995",
         "-42331082513074800310235591192684038643992230567515", "-585987448204883847382293085463216538195441649307505",
         "-85397342226735670654635508695465744950348885357650690581833014653136349617576232159238592126769012450", "-2",
         "229497100332829723225793155942582211131732478802480"},
    };
    uint64_t live = amb_live_objects();
    for (size_t row = 0; row < sizeof table / sizeof table[0]; row++) {
        AmbVal a = decimal(table[row][0]);
        AmbVal b = decimal(table[row][1]);
        expect_integer(amb_int_add(a, b), table[row][2]);
        expect_integer(amb_int_sub(a, b), table[row][3]);
        expect_integer(amb_int_mul(a, b), table[row][4]);
        expect_integer(amb_int_div(a, b), table[row][5]);
        expect_integer(amb_int_mod(a, b), table[row][6]);
        amb_dec(a);
        amb_dec(b);
        assert(amb_live_objects() == live);
    }
}

/* adds three stored arguments for the heap argument tests. */
static AmbVal sum3_slow(AmbPap *pap, AmbVal argument) {
    if (amb_pap_count(pap) == 2) {
        return amb_fixnum(amb_unfixnum(amb_pap_arg(pap, 0)) + amb_unfixnum(amb_pap_arg(pap, 1)) + amb_unfixnum(argument));
    }
    return amb_pap_extend(pap, argument);
}

/* checks partial applications whose saved argument is a heap value. */
static void test_pap_heap_argument(void) {
    uint64_t live = amb_live_objects();
    AmbVal ternary = amb_alloc_pap(NULL, sum3_slow, 3, 0, NULL);
    AmbVal heap = amb_alloc_con(1, 1);
    amb_con_set(heap, 0, amb_fixnum(1));
    AmbVal extended = amb_pap_extend((AmbPap *)ternary, heap);
    assert(((AmbObj *)heap)->rc == 1 && amb_pap_arg((AmbPap *)extended, 0) == heap);
    amb_dec(ternary);
    assert(amb_live_objects() == live + 2);
    amb_dec(extended);
    assert(amb_live_objects() == live);
}

/* checks extension and ownership when a partial application is copied. */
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

/* reads the reference count of a heap object for ownership assertions. */
static uint32_t rc_of(AmbVal value) {
    return ((AmbObj *)value)->rc;
}

/* creates a child object with one owned integer field. */
static AmbVal make_child(int64_t number) {
    AmbVal child = amb_alloc_con(1, 1);
    amb_con_set(child, 0, amb_fixnum(number));
    return child;
}

/* checks array allocation, access, mutation, and bounds failures. */
static void test_arrays(void) {
    uint64_t live = amb_live_objects();

    /* a zero-length array is still a heap array */
    uint64_t allocs = amb_total_allocs();
    uint64_t frees = amb_total_frees();
    AmbVal empty = amb_array_new(amb_fixnum(0), amb_fixnum(7));
    assert(amb_is_heap(empty) && ((AmbObj *)empty)->kind == AMB_KIND_ARRAY);
    assert(((AmbObj *)empty)->tag == 0 && ((AmbObj *)empty)->num_ptrs == 0 && rc_of(empty) == 1);
    assert(((AmbArray *)empty)->len == 0 && ((AmbArray *)empty)->cap == 0);
    assert(amb_array_length(empty) == amb_fixnum(0));
    assert(amb_total_allocs() == allocs + 1 && amb_live_objects() == live + 1);
    amb_dec(empty);
    assert(amb_total_frees() == frees + 1 && amb_live_objects() == live);

    /* immediate elements */
    AmbVal numbers = amb_array_new(amb_fixnum(3), amb_fixnum(5));
    assert(amb_array_length(numbers) == amb_fixnum(3) && ((AmbArray *)numbers)->cap == 3);
    for (int64_t index = 0; index < 3; index++) {
        assert(amb_array_get(numbers, amb_fixnum(index)) == amb_fixnum(5));
    }
    amb_dec(numbers);
    assert(amb_live_objects() == live);

    /* a heap initial value is retained once per element */
    AmbVal child = make_child(1);
    AmbVal shared_child = amb_array_new(amb_fixnum(3), child);
    assert(rc_of(child) == 4);
    AmbVal fetched = amb_array_get(shared_child, amb_fixnum(2));
    assert(fetched == child && rc_of(child) == 5);
    amb_dec(fetched);
    amb_dec(child);
    assert(rc_of(child) == 3 && amb_live_objects() == live + 2);
    amb_dec(shared_child);
    assert(amb_live_objects() == live);

    /* a unique set updates in place without allocating */
    AmbVal array = amb_array_new(amb_fixnum(3), amb_fixnum(0));
    AmbVal old = make_child(10);
    array = amb_array_set(array, amb_fixnum(1), old);
    AmbVal replacement = make_child(20);
    AmbVal before = array;
    allocs = amb_total_allocs();
    array = amb_array_set(array, amb_fixnum(1), replacement);
    assert(array == before && amb_total_allocs() == allocs);
    assert(amb_live_objects() == live + 2 && rc_of(replacement) == 1);
    assert(amb_array_get(array, amb_fixnum(0)) == amb_fixnum(0) && amb_array_get(array, amb_fixnum(2)) == amb_fixnum(0));
    AmbVal element = amb_array_get(array, amb_fixnum(1));
    assert(element == replacement && rc_of(replacement) == 2);
    amb_dec(element);
    amb_dec(array);
    assert(amb_live_objects() == live);

    /* a shared set copies and leaves the other owner unchanged */
    for (int array_first = 0; array_first < 2; array_first++) {
        AmbVal kept = make_child(1);
        AmbVal original = amb_array_new(amb_fixnum(3), kept);
        amb_dec(kept);
        amb_inc(original);
        AmbVal fresh = make_child(2);
        allocs = amb_total_allocs();
        AmbVal updated = amb_array_set(original, amb_fixnum(1), fresh);
        assert(updated != original && amb_total_allocs() == allocs + 1);
        assert(rc_of(original) == 1 && rc_of(updated) == 1 && rc_of(fresh) == 1);
        assert(rc_of(kept) == 5);
        AmbVal other = amb_array_get(original, amb_fixnum(1));
        assert(other == kept);
        amb_dec(other);
        AmbVal changed = amb_array_get(updated, amb_fixnum(1));
        assert(changed == fresh);
        amb_dec(changed);
        if (array_first) {
            amb_dec(original);
            amb_dec(updated);
        } else {
            amb_dec(updated);
            assert(rc_of(kept) == 3);
            amb_dec(original);
        }
        assert(amb_live_objects() == live);
    }

    /* storing the value an element already holds is safe */
    AmbVal same = make_child(3);
    AmbVal aliased = amb_array_new(amb_fixnum(2), same);
    amb_dec(same);
    amb_inc(same);
    aliased = amb_array_set(aliased, amb_fixnum(0), same);
    assert(rc_of(same) == 2);
    amb_dec(aliased);
    assert(amb_live_objects() == live);

    /* arrays nest and drain recursively */
    AmbVal inner = amb_array_new(amb_fixnum(2), amb_fixnum(1));
    AmbVal outer = amb_array_new(amb_fixnum(2), inner);
    amb_dec(inner);
    assert(rc_of(inner) == 2 && amb_live_objects() == live + 2);
    amb_dec(outer);
    assert(amb_live_objects() == live);
}

/* checks scalar and natural-number runtime primitives. */
static void test_scalar_and_nat_primitives(void) {
    uint64_t live = amb_live_objects();

    assert(amb_nat_to_int(amb_nullary(0)) == amb_fixnum(0));
    AmbVal nat = amb_nullary(0);
    for (int i = 0; i < 5; i++) {
        AmbVal next = amb_alloc_con(1, 1);
        amb_con_set(next, 0, nat);
        nat = next;
    }
    assert(amb_nat_to_int(nat) == amb_fixnum(5));
    amb_dec(nat);
    assert(amb_live_objects() == live);

    assert(amb_bool_eq(amb_bool(false), amb_bool(false)) == amb_bool(true));
    assert(amb_bool_eq(amb_bool(true), amb_bool(true)) == amb_bool(true));
    assert(amb_bool_eq(amb_bool(true), amb_bool(false)) == amb_bool(false));
    assert(amb_bool_eq(amb_bool(false), amb_bool(true)) == amb_bool(false));

    assert(amb_char_eq(amb_char('a'), amb_char('a')) == amb_bool(true));
    assert(amb_char_eq(amb_char('a'), amb_char('b')) == amb_bool(false));
    assert(amb_char_eq(amb_char(0x1f600), amb_char(0x1f600)) == amb_bool(true));

    assert(amb_char_to_int(amb_char('A')) == amb_fixnum(65));
    assert(amb_char_to_int(amb_char(0x10ffff)) == amb_fixnum(0x10ffff));
    assert(amb_int_to_char(amb_fixnum(0)) == amb_char(0));
    assert(amb_int_to_char(amb_fixnum('Z')) == amb_char('Z'));
    assert(amb_int_to_char(amb_fixnum(0x10ffff)) == amb_char(0x10ffff));
    assert(amb_live_objects() == live);
}

/* checks that freeing a deep value does not consume the C stack. */
static void test_deep_stack_safe_free(void) {
    uint64_t live = amb_live_objects();

    AmbVal chain = amb_nullary(0);
    for (int i = 0; i < 300000; i++) {
        AmbVal node = amb_alloc_con(1, 1);
        amb_con_set(node, 0, chain);
        chain = node;
    }
    assert(amb_live_objects() == live + 300000);
    amb_dec(chain);
    assert(amb_live_objects() == live);

    /* force the free worklist past its 64-entry inline buffer via a wide array
     * of deep constructor chains. */
    AmbVal wide = amb_array_new(amb_fixnum(200), amb_nullary(0));
    for (int64_t slot = 0; slot < 200; slot++) {
        AmbVal sub = amb_nullary(0);
        for (int depth = 0; depth < 64; depth++) {
            AmbVal node = amb_alloc_con(1, 1);
            amb_con_set(node, 0, sub);
            sub = node;
        }
        wide = amb_array_set(wide, amb_fixnum(slot), sub);
    }
    assert(amb_live_objects() == live + 1 + 200 * 64);
    amb_dec(wide);
    assert(amb_live_objects() == live);
}

/* checks that invalid integer character codes become the null character. */
static void test_invalid_character_codes(void) {
    assert(amb_int_to_char(amb_fixnum(-1)) == amb_char(0));
    assert(amb_int_to_char(amb_fixnum(0x110000)) == amb_char(0));
    assert(amb_int_to_char(amb_fixnum(0xD800)) == amb_char(0));
    AmbVal big_code = amb_int_from_decimal("4611686018427387904", 19);
    assert(amb_int_to_char(big_code) == amb_char(0));
    amb_dec(big_code);
    AmbVal large_code = amb_int_from_decimal("123456789012345678901234567890", 30);
    assert(amb_int_to_char(large_code) == amb_char(0));
    amb_dec(large_code);
    AmbVal negative_code = amb_int_from_decimal("-123456789012345678901234567890", 31);
    assert(amb_int_to_char(negative_code) == amb_char(0));
    amb_dec(negative_code);
}

/* triggers one invalid runtime operation selected by a test mode. */
static int abort_mode(const char *mode) {
    AmbVal one = amb_array_new(amb_fixnum(1), amb_fixnum(0));
    if (strcmp(mode, "array-get-negative") == 0) {
        amb_array_get(one, amb_fixnum(-1));
    } else if (strcmp(mode, "array-get-high") == 0) {
        amb_array_get(one, amb_fixnum(1));
    } else if (strcmp(mode, "array-set-high") == 0) {
        amb_array_set(one, amb_fixnum(1), amb_fixnum(2));
    } else if (strcmp(mode, "array-negative-length") == 0) {
        amb_array_new(amb_fixnum(-1), amb_fixnum(0));
    } else if (strcmp(mode, "array-wrong-kind") == 0) {
        amb_array_length(amb_alloc_con(1, 1));
    } else if (strcmp(mode, "nat-wrong-kind") == 0) {
        amb_nat_to_int(amb_fixnum(1));
    } else if (strcmp(mode, "bool-wrong-kind") == 0) {
        amb_bool_eq(amb_nullary(2), amb_bool(true));
    } else if (strcmp(mode, "char-eq-wrong-kind") == 0) {
        amb_char_eq(amb_fixnum(65), amb_char('A'));
    } else if (strcmp(mode, "char-to-int-wrong-kind") == 0) {
        amb_char_to_int(amb_nullary(0));
    } else if (strcmp(mode, "int-to-char-wrong-kind") == 0) {
        amb_int_to_char(amb_char('a'));
    }
    return 3;
}

/* runs the runtime checks and returns success only when ownership is drained. */
int main(int argc, char **argv) {
    if (argc > 1) {
        if (strcmp(argv[1], "invalid-int-to-char") == 0) {
            test_invalid_character_codes();
            return 0;
        }
        return abort_mode(argv[1]);
    }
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
    test_big_integers();
    test_multi_limb_oracles();
    test_floats();
    test_strings();
    test_effects();
    test_reset_reuse();
    test_pap_heap_argument();
    test_pap_extension(1);
    test_pap_extension(0);
    test_arrays();
    test_scalar_and_nat_primitives();
    test_invalid_character_codes();
    test_deep_stack_safe_free();
    assert(amb_live_objects() == 0);
    assert(amb_run_main(unit_action_entry) == 0);
    assert(amb_total_allocs() == amb_total_frees());
    printf("allocs=%llu frees=%llu live=%llu\n", (unsigned long long)amb_total_allocs(), (unsigned long long)amb_total_frees(), (unsigned long long)amb_live_objects());
    return 0;
}
