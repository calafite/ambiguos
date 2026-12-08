#include "amb_rts.h"

#include <assert.h>
#include <stdio.h>

extern uintptr_t amb_mkAdd(uintptr_t);
extern uintptr_t amb_mkAdd3(uintptr_t);
extern uintptr_t amb_mkAddRef(uintptr_t);
extern uintptr_t amb_applyOnce(uintptr_t, uintptr_t);
extern uintptr_t amb_applyTwo(uintptr_t, uintptr_t, uintptr_t);

int main(void) {
    AmbVal adder = amb_mkAdd(amb_fixnum(5));
    assert(amb_is_heap(adder) && amb_pap_count((AmbPap *)adder) == 1);
    assert(amb_apply1(adder, amb_fixnum(6)) == amb_fixnum(11));
    assert(amb_live_objects() == 1);
    amb_dec(adder);
    assert(amb_live_objects() == 0);

    AmbVal ternary = amb_mkAdd3(AMB_ERASED_UNIT);
    assert(amb_pap_count((AmbPap *)ternary) == 0);
    AmbVal one = amb_apply1(ternary, amb_fixnum(1));
    AmbVal two = amb_apply1(one, amb_fixnum(2));
    assert(amb_pap_count((AmbPap *)one) == 1 && amb_pap_count((AmbPap *)two) == 2);
    assert(amb_apply1(two, amb_fixnum(3)) == amb_fixnum(6));
    amb_dec(two);
    amb_dec(one);
    amb_dec(ternary);
    assert(amb_live_objects() == 0);

    AmbVal ten = amb_mkAdd(amb_fixnum(10));
    assert(amb_applyOnce(ten, amb_fixnum(4)) == amb_fixnum(14));
    amb_dec(ten);

    AmbVal reference = amb_mkAddRef(AMB_ERASED_UNIT);
    assert(amb_applyTwo(reference, amb_fixnum(3), amb_fixnum(4)) == amb_fixnum(7));
    amb_dec(reference);

    assert(amb_live_objects() == 0);
    assert(amb_total_allocs() == amb_total_frees());
    printf("llvm higher-order ok allocs=%llu\n", (unsigned long long)amb_total_allocs());
    return 0;
}
