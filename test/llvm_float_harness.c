/*
 * author: Walter Linhares
 * created: 2026-12-08
 * modified: 2026-12-18
 */
#include "amb_rts.h"

#include <assert.h>
#include <math.h>
#include <stdio.h>

extern uintptr_t amb_fCase(uintptr_t);
extern uintptr_t amb_fLit(uintptr_t);
extern uintptr_t amb_fNegZero(uintptr_t);
extern uintptr_t amb_fNan(uintptr_t);
extern uintptr_t amb_fInf(uintptr_t);
extern uintptr_t amb_fAdd(uintptr_t, uintptr_t);
extern uintptr_t amb_fMul(uintptr_t, uintptr_t);
extern uintptr_t amb_fNeg(uintptr_t);
extern uintptr_t amb_fSqrt(uintptr_t);
extern uintptr_t amb_fLt(uintptr_t, uintptr_t);
extern uintptr_t amb_fEq(uintptr_t, uintptr_t);
extern uintptr_t amb_fToInt(uintptr_t);
extern uintptr_t amb_fTrunc(uintptr_t);
extern uintptr_t amb_fFromInt(uintptr_t);

/* converts an owned runtime float to a c value and releases its box. */
static double take(AmbVal value) {
    double number = amb_float_value(value);
    amb_dec(value);
    return number;
}

/* runs generated float code and checks the runtime ownership invariant. */
int main(void) {
    uint64_t before_literals = amb_total_allocs();
    AmbVal first_literal = amb_fLit(AMB_ERASED_UNIT);
    AmbVal second_literal = amb_fLit(AMB_ERASED_UNIT);
    AmbVal negative_zero = amb_fNegZero(AMB_ERASED_UNIT);
    AmbVal second_negative_zero = amb_fNegZero(AMB_ERASED_UNIT);
    assert(amb_total_allocs() == before_literals);
    assert(first_literal == second_literal && negative_zero == second_negative_zero && first_literal != negative_zero);
    assert(amb_float_value(first_literal) == 1.5);
    assert(amb_float_value(negative_zero) == 0.0 && signbit(amb_float_value(negative_zero)));
    amb_dec(first_literal);
    amb_dec(second_literal);
    amb_dec(negative_zero);
    amb_dec(second_negative_zero);
    assert(isnan(take(amb_fNan(AMB_ERASED_UNIT))));
    double infinity = take(amb_fInf(AMB_ERASED_UNIT));
    assert(isinf(infinity) && infinity > 0);

    AmbVal a = amb_float_new(1.5);
    AmbVal b = amb_float_new(2.0);
    assert(take(amb_fAdd(a, b)) == 3.5);
    assert(take(amb_fMul(a, b)) == 3.0);
    assert(take(amb_fNeg(a)) == -1.5);
    AmbVal nine = amb_float_new(9.0);
    assert(take(amb_fSqrt(nine)) == 3.0);
    assert(amb_fLt(a, b) == amb_bool(true) && amb_fLt(b, a) == amb_bool(false));
    assert(amb_fEq(a, a) == amb_bool(true));
    AmbVal nan = amb_fNan(AMB_ERASED_UNIT);
    assert(amb_fEq(nan, nan) == amb_bool(false) && amb_fLt(nan, a) == amb_bool(false));
    amb_dec(nan);

    AmbVal half = amb_float_new(2.5);
    AmbVal odd = amb_float_new(3.5);
    AmbVal negative = amb_float_new(-2.7);
    assert(amb_fToInt(half) == amb_fixnum(2) && amb_fToInt(odd) == amb_fixnum(4));
    assert(amb_fTrunc(negative) == amb_fixnum(-2));
    assert(take(amb_fFromInt(amb_fixnum(-7))) == -7.0);

    amb_dec(a);
    amb_dec(b);
    amb_dec(nine);
    AmbVal one_and_half = amb_float_new(1.5);
    AmbVal positive_zero = amb_float_new(0.0);
    AmbVal other = amb_float_new(7.0);
    assert(amb_fCase(one_and_half) == amb_fixnum(1));
    AmbVal minus_zero = amb_float_new(-0.0);
    assert(amb_fCase(positive_zero) == amb_fixnum(2));
    assert(amb_fCase(minus_zero) == amb_fixnum(4));
    amb_dec(minus_zero);
    AmbVal not_a_number = amb_fNan(AMB_ERASED_UNIT);
    assert(amb_fCase(not_a_number) == amb_fixnum(4) && amb_fCase(other) == amb_fixnum(4));
    amb_dec(one_and_half);
    amb_dec(positive_zero);
    amb_dec(other);
    amb_dec(not_a_number);
    amb_dec(half);
    amb_dec(odd);
    amb_dec(negative);
    assert(amb_live_objects() == 0);
    assert(amb_total_allocs() == amb_total_frees());
    printf("llvm float ok allocs=%llu\n", (unsigned long long)amb_total_allocs());
    return 0;
}
