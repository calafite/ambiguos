#include "amb_rts.h"

#include <inttypes.h>
#include <stdio.h>

extern uintptr_t amb_main(void);

int main(void) {
    AmbVal result = amb_main();
    if (!amb_is_fixnum(result)) {
        return 2;
    }
    printf("%" PRId64 "\n", amb_unfixnum(result));
    amb_dec(result);
    return amb_live_objects() == 0 ? 0 : 3;
}
