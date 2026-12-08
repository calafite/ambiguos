#include "amb_rts.h"

#include <assert.h>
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

int main(void) {
    test_layout();
    test_fixnums();
    test_immediates();
    test_nullary_allocates_nothing();
    test_constructor_counting();
    test_nested_ownership();
    test_immortal();
    test_pap();
    assert(amb_live_objects() == 0);
    assert(amb_total_allocs() == amb_total_frees());
    printf("allocs=%llu frees=%llu live=%llu\n", (unsigned long long)amb_total_allocs(), (unsigned long long)amb_total_frees(), (unsigned long long)amb_live_objects());
    return 0;
}
