#include "amb_rts.h"

#include <stdio.h>
#include <stdlib.h>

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

uint64_t amb_live_objects(void) {
    return total_allocs - total_frees;
}

uint64_t amb_total_allocs(void) {
    return total_allocs;
}

uint64_t amb_total_frees(void) {
    return total_frees;
}
