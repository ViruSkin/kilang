/* The C side of the first kic: the one that the Rust implementation builds from examples/kic.ki.
 * It only hands over the command line; see examples/build-kic.sh.
 *
 * Ki:  (defn kic-main :in () :out (code u64) :eff (heap fs div io (err oom)) ...)
 * ABI: i32 kic_main(u64 *ret_out, void *err_out); result 0 = ok, 1 = out of memory
 */
#include <stdint.h>
#include <stdio.h>

extern int ki_argc;
extern char **ki_argv;
int32_t kic_main(uint64_t *ret_out, void *err_out);

int main(int argc, char **argv) {
    uint64_t code = 0;
    int32_t err = 0;
    ki_argc = argc;
    ki_argv = argv;
    if (kic_main(&code, &err) != 0) { fprintf(stderr, "kic: out of memory\n"); return 1; }
    return (int)code;
}
