#include "amb_rts.h"

#include <assert.h>
#include <stdio.h>

extern uintptr_t amb_main(void);

int main(void) {
    assert(amb_main() == amb_fixnum(42));
    assert(amb_live_objects() == 0);
    printf("llvm driver ok\n");
    return 0;
}
