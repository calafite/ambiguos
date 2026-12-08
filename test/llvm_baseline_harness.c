#include "amb_rts.h"

#include <assert.h>
#include <stdio.h>

extern uintptr_t amb_addmul(uintptr_t, uintptr_t);
extern uintptr_t amb_lessThan(uintptr_t, uintptr_t);
extern uintptr_t amb_mkPair(uintptr_t, uintptr_t);
extern uintptr_t amb_fstOf(uintptr_t);
extern uintptr_t amb_unwrapOr(uintptr_t, uintptr_t);
extern uintptr_t amb_caller(uintptr_t);
extern uintptr_t amb_fact(uintptr_t, uintptr_t);
extern uintptr_t amb_sumTo(uintptr_t, uintptr_t);
extern uintptr_t amb_mixed(uintptr_t);
extern uintptr_t amb_bigCase(uintptr_t);
extern uintptr_t amb_stringCase(uintptr_t);
extern uintptr_t amb_evenP(uintptr_t);
extern uintptr_t amb_oddP(uintptr_t);

int main(void) {
    assert(amb_addmul(amb_fixnum(2), amb_fixnum(5)) == amb_fixnum(21));
    assert(amb_addmul(amb_fixnum(-4), amb_fixnum(1)) == amb_fixnum(-9));
    assert(amb_lessThan(amb_fixnum(1), amb_fixnum(2)) == amb_bool(true));
    assert(amb_lessThan(amb_fixnum(2), amb_fixnum(2)) == amb_bool(false));

    AmbVal pair = amb_mkPair(amb_fixnum(7), amb_fixnum(8));
    assert(amb_is_heap(pair) && amb_value_tag(pair) == 0);
    assert(amb_fstOf(pair) == amb_fixnum(7));
    assert(amb_live_objects() == 1);
    amb_dec(pair);
    assert(amb_live_objects() == 0);

    assert(amb_unwrapOr(amb_nullary(0), amb_fixnum(9)) == amb_fixnum(9));
    AmbVal just = amb_alloc_con(1, 1);
    amb_con_set(just, 0, amb_fixnum(3));
    assert(amb_unwrapOr(just, amb_fixnum(9)) == amb_fixnum(3));
    amb_dec(just);

    assert(amb_caller(amb_fixnum(4)) == amb_fixnum(15));
    assert(amb_fact(amb_fixnum(5), amb_fixnum(1)) == amb_fixnum(120));
    assert(amb_sumTo(amb_fixnum(100000), amb_fixnum(0)) == amb_fixnum(5000050000LL));
    assert(amb_evenP(amb_fixnum(10)) == amb_bool(true));
    assert(amb_evenP(amb_fixnum(7)) == amb_bool(false));
    assert(amb_oddP(amb_fixnum(100001)) == amb_bool(true));

    assert(amb_mixed(amb_nullary(0)) == amb_fixnum(100));
    assert(amb_mixed(amb_fixnum(7)) == amb_fixnum(200));
    assert(amb_mixed(amb_char('a')) == amb_fixnum(300));
    assert(amb_mixed(amb_fixnum(8)) == amb_fixnum(400));
    assert(amb_mixed(amb_char('b')) == amb_fixnum(400));
    assert(amb_mixed(AMB_ERASED_UNIT) == amb_fixnum(400));
    assert(amb_mixed(amb_nullary(1)) == amb_fixnum(400));

    AmbVal matching = amb_int_from_decimal("100000000000000000000", 21);
    assert(amb_bigCase(matching) == amb_fixnum(1));
    amb_dec(matching);
    AmbVal different = amb_int_from_decimal("100000000000000000001", 21);
    assert(amb_bigCase(different) == amb_fixnum(2) && amb_bigCase(amb_fixnum(5)) == amb_fixnum(2));
    amb_dec(different);

    AmbVal same = amb_string_new("ab", 2);
    AmbVal longer = amb_string_new("abc", 3);
    assert(amb_stringCase(same) == amb_fixnum(1) && amb_stringCase(longer) == amb_fixnum(2) && amb_stringCase(amb_nullary(0)) == amb_fixnum(2));
    amb_dec(same);
    amb_dec(longer);

    assert(amb_live_objects() == 0);
    assert(amb_total_allocs() == amb_total_frees());
    printf("llvm baseline ok allocs=%llu\n", (unsigned long long)amb_total_allocs());
    return 0;
}
