/* Command-line wrapper around the compiler written in Ki (examples/kc.ki). See examples/build-kc.sh.
 *
 * Ki:  (defn compile :rgn (p1 p2) :in ((src-path (& p1 str)) (out-path (& p2 str)) (t u64)) :out (n u64)
 *                    :eff (fs heap div (err io-error) (err oom) (err cerr)) ...)
 * ABI: i32 compile(region *p1, region *p2, const str *src, const str *out, u64 t, u64 *ret_out, void *err_out)
 *      result 0 = ok, 1 = io-error, 2 = oom, 3 = cerr
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { const char *ptr; uint64_t len; } ki_str;
/* (deftype cerr (enum (syntax u64) (full) (target))): i32 tag, then the payload at offset 8 */
typedef struct { int32_t tag; uint64_t pos; } cerr;
int32_t compile(void *p1, void *p2, const ki_str *src, const ki_str *out, uint64_t t, uint64_t *ret_out, void *err_out);

int main(int argc, char **argv) {
    uint64_t t;
    if (argc == 4 && strcmp(argv[1], "arm64") == 0) t = 0;
    else if (argc == 4 && strcmp(argv[1], "riscv64") == 0) t = 1;
    else { fprintf(stderr, "usage: kc arm64|riscv64 SOURCE OUTPUT\n"); return 2; }
    ki_str src = {argv[2], strlen(argv[2])}, out = {argv[3], strlen(argv[3])};
    uint64_t n = 0;
    union { int32_t code; cerr c; } err;
    memset(&err, 0, sizeof err);
    switch (compile(NULL, NULL, &src, &out, t, &n, &err)) {
    case 0: return 0;
    case 1: fprintf(stderr, "kc: i/o error %d\n", err.code); return 1;
    case 2: fprintf(stderr, "kc: out of memory\n"); return 1;
    default:
        if (err.c.tag == 0) fprintf(stderr, "kc: %s: syntax error at offset %llu\n", argv[2], (unsigned long long)err.c.pos);
        else if (err.c.tag == 1) fprintf(stderr, "kc: the program is too large\n");
        else fprintf(stderr, "kc: unknown target\n");
        return 1;
    }
}
