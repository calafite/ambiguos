/*
 * author: Walter Linhares
 * created: 2026-12-08
 * modified: 2026-12-27
 */
/* runtime ABI for natively compiled Ambiguos programs: tagged values,
 * constructor and partial-application objects, and reference counting.
 *
 * value encoding (low bits):
 *   00  heap pointer to an AmbObj (never zero)
 *   x1  fixnum, a 63-bit signed integer in [-2^62, 2^62-1]
 *   10  immediate; bits 2..7 select the subkind, the payload starts at bit 8
 *         nullary constructor  (tag << 8) | 0x02
 *         character            (code point << 8) | 0x06
 *         erased token         0x0a
 */
#ifndef AMB_RTS_H
#define AMB_RTS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define AMB_STATIC_ASSERT(condition, name) typedef char amb_assert_##name[(condition) ? 1 : -1]

typedef uintptr_t AmbVal;

typedef enum {
    AMB_KIND_CON = 0,
    AMB_KIND_PAP = 1,
    AMB_KIND_FLOAT = 2,
    AMB_KIND_BIGINT = 3,
    AMB_KIND_STRING = 4,
    AMB_KIND_ARRAY = 5,
    AMB_KIND_REUSE = 6 /* a reset constructor block: erased fields, not a value */
} AmbKind;

typedef struct {
    uint32_t rc; /* UINT32_MAX marks an immortal object */
    uint16_t tag;
    uint8_t kind;
    uint8_t num_ptrs;
} AmbObj;

typedef struct {
    AmbObj hdr;
    AmbVal fields[];
} AmbCon;

typedef struct AmbPap AmbPap;
typedef AmbVal (*AmbSlowFn)(AmbPap *pap, AmbVal argument);

struct AmbPap {
    AmbObj hdr;
    AmbSlowFn fn_clos;
    void *fn_fast;
    uint16_t arity;
    uint16_t n_args;
    AmbVal args[];
};

typedef struct {
    AmbObj hdr;
    double value;
} AmbFloat;

/* big integers: an integer outside the fixnum range. the sign is exactly -1 or
 * +1 (zero is always a fixnum) and the magnitude is canonical: len > 0 limbs of
 * base 2^32, little-endian, the top limb nonzero. every integer operation
 * returns a fixnum whenever the result fits, so a boxed integer is always out
 * of fixnum range. */
typedef struct {
    AmbObj hdr; /* kind BIGINT, num_ptrs 0 */
    int32_t sign;
    uint32_t len;
    uint32_t limbs[];
} AmbBigInt;

/* UTF-8 text. a nonempty string is either self-owned (its bytes follow the
 * header) or a slice into a root string that it keeps alive through owner. the
 * empty string is the immediate nullary tag 0, the same value as the empty
 * list, so strings and lists of characters stay interchangeable. */
typedef struct {
    AmbObj hdr; /* kind STRING; tag 1 when nonempty */
    uint64_t byte_len;
    uint64_t char_len;
    const char *data;
    AmbObj *owner;
} AmbString;

/* owned copy-on-write array of values. len elements are live; cap is the
 * allocated capacity (always equal to len today). the elements are traced by
 * amb_free_slow, not through num_ptrs. */
typedef struct {
    AmbObj hdr; /* kind ARRAY, num_ptrs 0 */
    uint64_t len;
    uint64_t cap;
    AmbVal elems[];
} AmbArray;

AMB_STATIC_ASSERT(sizeof(uint32_t) == 4, limbs_are_thirty_two_bits);
AMB_STATIC_ASSERT(sizeof(AmbObj) == 8, object_header_is_eight_bytes);
AMB_STATIC_ASSERT(sizeof(AmbVal) == 8, values_are_eight_bytes);
AMB_STATIC_ASSERT(sizeof(AmbVal) == sizeof(void *), values_are_pointer_wide);
AMB_STATIC_ASSERT(sizeof(AmbVal) == sizeof(uintptr_t), values_are_uintptr);
AMB_STATIC_ASSERT(offsetof(AmbCon, fields) == 8, constructor_fields_follow_header);
AMB_STATIC_ASSERT(offsetof(AmbArray, len) == 8, array_length_follows_header);
AMB_STATIC_ASSERT(offsetof(AmbArray, cap) == 16, array_capacity_offset);
AMB_STATIC_ASSERT(offsetof(AmbArray, elems) == 24, array_elements_offset);
AMB_STATIC_ASSERT(offsetof(AmbFloat, value) == 8, float_payload_follows_header);
AMB_STATIC_ASSERT(offsetof(AmbString, byte_len) == 8, string_length_follows_header);
AMB_STATIC_ASSERT(offsetof(AmbString, char_len) == 16, string_character_length_offset);
AMB_STATIC_ASSERT(offsetof(AmbString, data) == 24, string_data_offset);
AMB_STATIC_ASSERT(offsetof(AmbString, owner) == 32, string_owner_offset);
AMB_STATIC_ASSERT(sizeof(AmbString) == 40, string_object_size);

#define AMB_TAG_MASK ((AmbVal)3)
#define AMB_HEAP_BITS ((AmbVal)0)
#define AMB_FIXNUM_BIT ((AmbVal)1)
#define AMB_IMMEDIATE_BITS ((AmbVal)2)
#define AMB_IMMORTAL_RC UINT32_MAX
#define AMB_ERASED_UNIT ((AmbVal)0x0a)

#define AMB_FIXNUM_MIN (-((int64_t)1 << 62))
#define AMB_FIXNUM_MAX ((((int64_t)1 << 62) - 1))

static inline bool amb_is_heap(AmbVal value) {
    return (value & AMB_TAG_MASK) == AMB_HEAP_BITS && value != 0;
}

static inline bool amb_is_fixnum(AmbVal value) {
    return (value & AMB_FIXNUM_BIT) != 0;
}

static inline bool amb_is_immediate(AmbVal value) {
    return (value & AMB_TAG_MASK) == AMB_IMMEDIATE_BITS;
}

/* precondition: AMB_FIXNUM_MIN <= number <= AMB_FIXNUM_MAX. */
static inline AmbVal amb_fixnum(int64_t number) {
    uint64_t bits;
    memcpy(&bits, &number, sizeof bits);
    return (AmbVal)((bits << 1) | 1u);
}

static inline int64_t amb_unfixnum(AmbVal value) {
    uint64_t payload = (uint64_t)value >> 1;
    uint64_t sign = (uint64_t)1 << 62;
    uint64_t extended = (payload ^ sign) - sign;
    int64_t number;
    memcpy(&number, &extended, sizeof number);
    return number;
}

static inline AmbVal amb_nullary(uint16_t tag) {
    return (AmbVal)(((uint64_t)tag << 8) | 0x02u);
}

static inline uint16_t amb_nullary_tag(AmbVal value) {
    return (uint16_t)(value >> 8);
}

static inline AmbVal amb_char(uint32_t code_point) {
    uint32_t checked = code_point > 0x10ffffu ? 0u : code_point;
    return (AmbVal)(((uint64_t)checked << 8) | 0x06u);
}

static inline uint32_t amb_char_codepoint(AmbVal value) {
    return (uint32_t)(value >> 8);
}

AmbVal amb_alloc_con(uint16_t tag, uint8_t num_fields);
AmbVal amb_alloc_pap(void *fn_fast, AmbSlowFn fn_clos, uint16_t arity, uint16_t n_args, const AmbVal *args);
void amb_inc(AmbVal value);
void amb_dec(AmbVal value);
void amb_free_slow(AmbObj *object);
/* application ABI: amb_apply1 and slow entries borrow the function and
 * CONSUME one owned argument; the returned value is owned by the caller.
 * amb_pap_extend borrows its PAP and consumes the new argument (it moves into
 * the extended PAP without a new reference), taking its own reference to every
 * old capture, so the original PAP stays valid and both can be released in
 * either order. amb_pap_arg is borrowed. all three abort on a null or non-PAP value, and extend aborts
 * unless the result would still be under-saturated. */
AmbVal amb_apply1(AmbVal function, AmbVal argument);
uint16_t amb_pap_count(const AmbPap *pap);
AmbVal amb_pap_arg(const AmbPap *pap, uint16_t index);
AmbVal amb_pap_extend(AmbPap *pap, AmbVal argument);
/* constructor access. amb_con_get BORROWS the source and returns an OWNED
 * value: a projected heap field gains a reference that the caller must
 * release, immediates need nothing, and a packed string's head is an immediate
 * character while its tail is an owned slice. amb_con_set transfers ownership
 * of the field into the constructor without touching reference counts. */
uint16_t amb_value_tag(AmbVal value);
AmbVal amb_con_get(AmbVal value, uint8_t index);
void amb_con_set(AmbVal value, uint8_t index, AmbVal field);
AmbVal amb_bool(bool value); /* false is tag 0, True is tag 1 */

/* scalar and natural-number primitives. operands are borrowed and results
 * owned. */
AmbVal amb_nat_to_int(AmbVal nat);
AmbVal amb_bool_eq(AmbVal left, AmbVal right);
AmbVal amb_char_eq(AmbVal left, AmbVal right);
AmbVal amb_char_to_int(AmbVal ch);
AmbVal amb_int_to_char(AmbVal value);

/* integer primitives over arbitrary-precision integers. operands are borrowed
 * and results owned: a fixnum whenever the value fits, otherwise a boxed big
 * integer. division is floored and modulo has the divisor's sign. both are
 * total: a zero divisor yields a zero quotient and the dividend as remainder.
 * a negative exponent yields 0. */
AmbVal amb_int_from_decimal(const char *digits, uint64_t length);
AmbVal amb_int_add(AmbVal left, AmbVal right);
AmbVal amb_int_sub(AmbVal left, AmbVal right);
AmbVal amb_int_mul(AmbVal left, AmbVal right);
AmbVal amb_int_neg(AmbVal value);
AmbVal amb_int_div(AmbVal left, AmbVal right);
AmbVal amb_int_mod(AmbVal left, AmbVal right);
AmbVal amb_int_pow(AmbVal base, AmbVal exponent);
AmbVal amb_int_eq(AmbVal left, AmbVal right);
AmbVal amb_int_ne(AmbVal left, AmbVal right);
AmbVal amb_int_lt(AmbVal left, AmbVal right);
AmbVal amb_int_le(AmbVal left, AmbVal right);
AmbVal amb_int_gt(AmbVal left, AmbVal right);
AmbVal amb_int_ge(AmbVal left, AmbVal right);

/* boxed IEEE doubles. every operation borrows its operands and returns an
 * owned value; comparisons follow C semantics (false for NaN). conversions to
 * integers return 0 for NaN and infinities and otherwise return an arbitrary-
 * precision Int. amb_float_to_int rounds to nearest, ties to even. */
AmbVal amb_float_new(double value);
double amb_float_value(AmbVal value);
AmbVal amb_float_add(AmbVal left, AmbVal right);
AmbVal amb_float_sub(AmbVal left, AmbVal right);
AmbVal amb_float_mul(AmbVal left, AmbVal right);
AmbVal amb_float_div(AmbVal left, AmbVal right);
AmbVal amb_float_neg(AmbVal value);
AmbVal amb_float_eq(AmbVal left, AmbVal right);
/* returns true only for identical non-nan float representations. */
AmbVal amb_float_pattern_eq(AmbVal left, AmbVal right);
AmbVal amb_float_lt(AmbVal left, AmbVal right);
AmbVal amb_float_le(AmbVal left, AmbVal right);
AmbVal amb_float_gt(AmbVal left, AmbVal right);
AmbVal amb_float_ge(AmbVal left, AmbVal right);
AmbVal amb_float_sqrt(AmbVal value);
AmbVal amb_float_sin(AmbVal value);
AmbVal amb_float_cos(AmbVal value);
AmbVal amb_float_exp(AmbVal value);
AmbVal amb_float_log(AmbVal value);
AmbVal amb_int_to_float(AmbVal value);
AmbVal amb_float_to_int(AmbVal value);
AmbVal amb_float_truncate(AmbVal value);

/* strings. arguments are borrowed and results owned. primitives accept packed
 * strings and ordinary Nil/Cons lists of characters alike; amb_con_get on a
 * nonempty string returns the head character and an owned O(1) tail slice.
 * invalid UTF-8 decodes as U+FFFD, one byte at a time. */
AmbVal amb_string_new(const char *utf8, uint64_t byte_len);
const char *amb_string_data(AmbVal value);
uint64_t amb_string_byte_len(AmbVal value);
AmbVal amb_string_append(AmbVal left, AmbVal right);
AmbVal amb_string_length(AmbVal value);
AmbVal amb_string_eq(AmbVal left, AmbVal right);
AmbVal amb_string_index(AmbVal value, AmbVal index);
AmbVal amb_string_slice(AmbVal value, AmbVal start);
AmbVal amb_string_to_list(AmbVal value);
AmbVal amb_list_to_string(AmbVal value);
AmbVal amb_int_to_string(AmbVal value);
AmbVal amb_float_to_string(AmbVal value);
AmbVal amb_char_to_string(AmbVal value);

/* effects. the world token is borrowed and ignored. text and path arguments
 * may be packed strings or lists of characters. every failure to read, write,
 * open or close aborts loudly. putstr/putstrln/writefile return Unit. */
AmbVal amb_io_putstr(AmbVal text, AmbVal world);
AmbVal amb_io_putstrln(AmbVal text, AmbVal world);
AmbVal amb_io_getline(AmbVal world);
AmbVal amb_io_readfile(AmbVal path, AmbVal world);
AmbVal amb_io_writefile(AmbVal path, AmbVal contents, AmbVal world);
/* runs an IO action: obtains it from entry_fn, applies it to the world token,
 * releases both, flushes the standard streams, and returns 0 iff no object is
 * left alive. when AMB_RTS_REPORT_REUSE is set it first prints one line,
 * "amb_rts: reuse hits=<n> misses=<n>", to stderr. */
int amb_run_main(AmbVal (*entry_fn)(void));

/* constructor reuse. amb_reset CONSUMES one owned reference. if the value is a
 * heap constructor with rc == 1 and at least min_fields fields, and the
 * environment variable AMB_RTS_FORCE_SHARE is unset, it releases every field
 * (each slot is overwritten with AMB_ERASED_UNIT before the release), counts a
 * reuse hit, and returns the same block as a token. otherwise it counts a miss,
 * releases the reference (immediates need nothing) and returns 0. strings,
 * PAPs, floats, immortal and shared objects always miss.
 * amb_reuse CONSUMES a token: a 0 token allocates like amb_alloc_con; a real
 * token must be a unique reset constructor with capacity for num_fields, or
 * the runtime aborts. Zero fields release the block and return the immediate
 * nullary. fields stay erased until amb_con_set installs new owned values. */
AmbVal amb_reset(AmbVal value, uint8_t min_fields);
AmbVal amb_reuse(AmbVal token, uint16_t tag, uint8_t num_fields);
uint64_t amb_reuse_hits(void);
uint64_t amb_reuse_misses(void);

/* arrays. new borrows length and initial and returns one owned array of exactly
 * length elements, each holding its own reference to initial; length must be an
 * Int in [0, AMB_FIXNUM_MAX] ("array length out of range" otherwise), and a
 * zero length is still a heap array. length borrows the array and returns a
 * fixnum. get borrows the array and index and returns an owned element. set
 * CONSUMES one owned array reference and one owned replacement and returns one
 * owned array: a unique array (rc 1) is updated in place with no allocation,
 * releasing the old element after storing the replacement; a shared or
 * immortal array is copied exactly (unchanged elements retained, the input
 * reference released) so every other owner sees it unchanged. the index is
 * checked before anything is consumed. out-of-range indices abort with "array
 * index out of bounds" and a non-array operand with "expected an array". */
AmbVal amb_array_new(AmbVal length, AmbVal initial);
AmbVal amb_array_length(AmbVal array);
AmbVal amb_array_get(AmbVal array, AmbVal index);
AmbVal amb_array_set(AmbVal array, AmbVal index, AmbVal value);

uint64_t amb_live_objects(void);
uint64_t amb_total_allocs(void);
uint64_t amb_total_frees(void);

#ifdef __cplusplus
}
#endif

#endif
