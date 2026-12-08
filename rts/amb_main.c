#include "amb_rts.h"

extern AmbVal amb_main(void);

int main(void) {
    return amb_run_main(amb_main);
}
