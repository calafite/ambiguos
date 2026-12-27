/*
 * author: Walter Linhares
 * created: 2026-12-08
 * modified: 2026-12-27
 */
#include "amb_rts.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

extern uintptr_t amb_sAscii(uintptr_t);
extern uintptr_t amb_sUni(uintptr_t);
extern uintptr_t amb_sEmpty(uintptr_t);
extern uintptr_t amb_sAppend(uintptr_t, uintptr_t);
extern uintptr_t amb_sLen(uintptr_t);
extern uintptr_t amb_sEq(uintptr_t, uintptr_t);
extern uintptr_t amb_sIndex(uintptr_t, uintptr_t);
extern uintptr_t amb_sSlice(uintptr_t, uintptr_t);
extern uintptr_t amb_sToList(uintptr_t);
extern uintptr_t amb_sFromList(uintptr_t);
extern uintptr_t amb_sInt(uintptr_t);
extern uintptr_t amb_sFloat(uintptr_t);
extern uintptr_t amb_sChar(uintptr_t);
extern uintptr_t amb_sTail(uintptr_t);

/* checks the bytes of an owned string and then releases it. */
static void expect_text(AmbVal value, const char *expected) {
    assert(amb_string_byte_len(value) == strlen(expected));
    assert(memcmp(amb_string_data(value), expected, strlen(expected)) == 0);
    amb_dec(value);
}

/* exercises generated string operations and checks runtime ownership. */
int main(void) {
    const char *unicode = "h\xc3\xa9llo\xf0\x9f\x98\x80";
    uint64_t before_literals = amb_total_allocs();
    AmbVal first_ascii = amb_sAscii(AMB_ERASED_UNIT);
    AmbVal second_ascii = amb_sAscii(AMB_ERASED_UNIT);
    assert(first_ascii == second_ascii && amb_total_allocs() == before_literals);
    amb_dec(first_ascii);
    amb_dec(second_ascii);
    AmbVal ascii = amb_sAscii(AMB_ERASED_UNIT);
    AmbVal uni = amb_sUni(AMB_ERASED_UNIT);
    assert(amb_sEmpty(AMB_ERASED_UNIT) == amb_nullary(0));
    assert(amb_string_byte_len(ascii) == 5 && memcmp(amb_string_data(ascii), "hello", 5) == 0);
    assert(amb_string_byte_len(uni) == 10 && memcmp(amb_string_data(uni), unicode, 10) == 0);

    assert(amb_sLen(ascii) == amb_fixnum(5) && amb_sLen(uni) == amb_fixnum(6));
    assert(amb_sEq(ascii, ascii) == amb_bool(true) && amb_sEq(ascii, uni) == amb_bool(false));
    expect_text(amb_sAppend(ascii, uni), "helloh\xc3\xa9llo\xf0\x9f\x98\x80");

    AmbVal found = amb_sIndex(uni, amb_fixnum(5));
    assert(amb_value_tag(found) == 1 && amb_char_codepoint(amb_con_get(found, 0)) == 0x1F600);
    amb_dec(found);
    assert(amb_sIndex(uni, amb_fixnum(6)) == amb_nullary(0));
    expect_text(amb_sSlice(uni, amb_fixnum(4)), "o\xf0\x9f\x98\x80");
    assert(amb_sSlice(uni, amb_fixnum(6)) == amb_nullary(0));

    AmbVal listed = amb_sToList(uni);
    assert(amb_value_tag(listed) == 1 && amb_char_codepoint(amb_con_get(listed, 0)) == 'h');
    AmbVal packed = amb_sFromList(listed);
    assert(amb_sEq(packed, uni) == amb_bool(true));
    amb_dec(packed);
    amb_dec(listed);

    assert(((AmbObj *)ascii)->rc == UINT32_MAX && ((AmbObj *)uni)->rc == UINT32_MAX);
    expect_text(amb_sTail(ascii), "ello");
    assert(((AmbObj *)ascii)->rc == UINT32_MAX);

    AmbVal heap = amb_string_new("hello", 5);
    AmbVal tail = amb_sTail(heap);
    assert(((AmbObj *)heap)->rc == 2);
    expect_text(tail, "ello");
    assert(((AmbObj *)heap)->rc == 1);
    amb_dec(heap);

    expect_text(amb_sInt(amb_fixnum(-12)), "-12");
    AmbVal number = amb_float_new(2.5);
    expect_text(amb_sFloat(number), "2.5");
    amb_dec(number);
    expect_text(amb_sChar(amb_char(0x20AC)), "\xe2\x82\xac");

    amb_dec(ascii);
    amb_dec(uni);
    assert(amb_live_objects() == 0);
    assert(amb_total_allocs() == amb_total_frees());
    printf("llvm string ok allocs=%llu\n", (unsigned long long)amb_total_allocs());
    return 0;
}
