/* A C program that calls Ki code compiled to an object file. See examples/build-wc.sh.
 *
 * Ki:  (defn count-lines :rgn (p) :in ((path (& p str))) :out (n u64)
 *                        :eff (fs heap (err io-error) (err oom)) ...)
 * ABI: i32 count_lines(region *p, const str *path, u64 *ret_out, void *err_out)
 *      result 0 = ok, 1 = io-error (code in err_out), 2 = oom
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { const char *ptr; uint64_t len; } ki_str;
int32_t count_lines(void *p, const ki_str *path, uint64_t *ret_out, void *err_out);
int64_t clamp(int64_t x, int64_t lo, int64_t hi);

int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        ki_str path = {argv[i], strlen(argv[i])};
        uint64_t n = 0;
        int32_t err[2] = {0, 0};
        int32_t tag = count_lines(NULL, &path, &n, err);
        if (tag == 0) printf("%llu %s\n", (unsigned long long)n, argv[i]);
        else if (tag == 1) printf("%s: io-error %d\n", argv[i], err[0]);
        else printf("%s: out of memory\n", argv[i]);
    }
    printf("clamp(42, 0, 10) = %lld\n", (long long)clamp(42, 0, 10));
    return 0;
}
