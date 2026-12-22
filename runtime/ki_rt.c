/* Run-time support for Ki programs compiled to object files (hosted targets).
 * The JIT uses the same functions, implemented in old/rust/src/compile.rs (mod rt).
 * On bare metal only ki_abort is needed, unless regions are used. */
#include <fcntl.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/socket.h>
#include <signal.h>
#include <time.h>
#include <sys/mman.h>
#include <sys/stat.h>

typedef struct chunk { struct chunk *next; } chunk;
typedef struct { chunk *chunks; uint8_t *cur; size_t left; } region;
typedef struct { const uint8_t *ptr; uint64_t len; } fat;

void ki_abort(int32_t code) {
    static const char *why[] = {"unknown", "integer overflow", "array index out of bounds", "division by zero",
                                "cast out of range", "no match arm applies", "out of memory",
                                "the condition of a function called through a value does not hold"};
    fprintf(stderr, "ki: aborted: %s\n", why[code >= 1 && code <= 7 ? code : 0]);
    exit(3);
}

region *ki_region_new(void) { return calloc(1, sizeof(region)); }

void *ki_region_alloc(region *r, uint64_t size, uint64_t align) {
    if (!r || size > ((uint64_t)1 << 47)) return NULL;
    size_t pad = (align - (uintptr_t)r->cur % align) % align;
    if (!r->cur || pad + size > r->left) {
        size_t n = size + align > 65536 ? size + align : 65536;
        chunk *c = malloc(sizeof(chunk) + 16 + n);
        if (!c) return NULL;
        c->next = r->chunks;
        r->chunks = c;
        r->cur = (uint8_t *)c + 16;
        r->left = n;
        pad = (align - (uintptr_t)r->cur % align) % align;
    }
    uint8_t *out = r->cur + pad;
    r->cur = out + size;
    r->left -= pad + size;
    return out;
}

/* The array of old bytes at p made new bytes long: in place when it is the last thing allocated in the chunk and the
 * chunk has room; else in a new place (a chunk with room to grow as much again), the old bytes copied. */
void *ki_region_grow(region *r, uint8_t *p, uint64_t old, uint64_t new, uint64_t align) {
    if (!r || new > ((uint64_t)1 << 46)) return NULL;
    if (p && r->cur && p + old == r->cur && new - old <= r->left) {
        r->cur = p + new;
        r->left -= new - old;
        return p;
    }
    size_t pad = (align - (uintptr_t)r->cur % align) % align;
    if (!r->cur || pad + new > r->left) {
        size_t n = 2 * new + align > 65536 ? 2 * new + align : 65536;
        chunk *c = malloc(sizeof(chunk) + 16 + n);
        if (!c) return NULL;
        c->next = r->chunks;
        r->chunks = c;
        r->cur = (uint8_t *)c + 16;
        r->left = n;
    }
    uint8_t *q = ki_region_alloc(r, new, align);
    if (q && old) memcpy(q, p, old);
    return q;
}

void ki_region_free(region *r) {
    if (!r) return;
    for (chunk *c = r->chunks; c;) { chunk *n = c->next; free(c); c = n; }
    free(r);
}

void *ki_alloc(uint64_t size, uint64_t align) {
    void *p = aligned_alloc(align < 8 ? 8 : align, (size + 7) / 8 * 8);
    if (!p) ki_abort(6);
    return p;
}
void ki_free(void *p, uint64_t size, uint64_t align) { (void)size; (void)align; free(p); }

/* externs of the examples: (deftype io-error (struct (code i32))), (deftype file (struct (fd i32))) */
int32_t ki_fs_open(region *p, const fat *path, int32_t *ret, int32_t *err) {
    (void)p;
    char *z = malloc(path->len + 1);
    if (!z) { *err = ENOMEM; return 1; }
    memcpy(z, path->ptr, path->len);
    z[path->len] = 0;
    int fd = open(z, O_RDONLY);
    free(z);
    if (fd < 0) { *err = errno; return 1; }
    *ret = fd;
    return 0;
}

int32_t ki_fs_read_all(region *r, region *b, const int32_t *f, fat *ret, int32_t *err) {
    (void)b;
    size_t cap = 4096, len = 0;
    uint8_t *buf = malloc(cap);
    if (!buf) return 2;
    for (;;) {
        ssize_t n = read(*f, buf + len, cap - len);
        if (n < 0) { *err = errno; free(buf); return 1; }
        if (n == 0) break;
        len += (size_t)n;
        if (len == cap) {
            uint8_t *nb = realloc(buf, cap *= 2);
            if (!nb) { free(buf); return 2; }
            buf = nb;
        }
    }
    uint8_t *out = ki_region_alloc(r, len ? len : 1, 1);
    if (!out) { free(buf); return 2; }
    memcpy(out, buf, len);
    free(buf);
    ret->ptr = out;
    ret->len = len;
    return 0;
}

void ki_fs_close(const int32_t *f) { close(*f); }

/* writes the first n bytes; the file is created executable */
int32_t ki_fs_write(region *p, region *b, const fat *path, const fat *data, uint64_t n, int32_t *err) {
    (void)p; (void)b;
    char *z = malloc(path->len + 1);
    if (!z) { *err = ENOMEM; return 1; }
    memcpy(z, path->ptr, path->len);
    z[path->len] = 0;
    int fd = open(z, O_WRONLY | O_CREAT | O_TRUNC, 0755);
    free(z);
    if (fd < 0) { *err = errno; return 1; }
    if (n > data->len) n = data->len;
    for (uint64_t off = 0; off < n;) {
        ssize_t w = write(fd, data->ptr + off, n - off);
        if (w < 0) { *err = errno; close(fd); return 1; }
        off += (uint64_t)w;
    }
    close(fd);
    return 0;
}

/* Thin operating-system externs (see mod rt in old/rust/src/compile.rs). The program's main sets ki_argc, ki_argv. */
int ki_argc;
char **ki_argv;
uint64_t ki_os_argc(void) { return (uint64_t)ki_argc; }
uint8_t ki_os_arg(uint64_t i, uint64_t j) {
    if (i >= (uint64_t)ki_argc || j > strlen(ki_argv[i])) return 0;
    return (uint8_t)ki_argv[i][j];
}
uint64_t ki_os_open(region *p, const fat *path, uint64_t flags, uint64_t mode) {
    (void)p;
    if (!memchr(path->ptr, 0, path->len)) return UINT64_MAX;
    int fd = flags == 0 ? open((const char *)path->ptr, O_RDONLY)
                        : open((const char *)path->ptr, O_WRONLY | O_CREAT | O_TRUNC, (mode_t)mode);
    return fd < 0 ? UINT64_MAX : (uint64_t)fd;
}
uint64_t ki_os_read(region *b, uint64_t fd, const fat *buf, uint64_t at, uint64_t n) {
    (void)b;
    if (at > buf->len || n > buf->len - at) return UINT64_MAX;
    ssize_t k = read((int)fd, (uint8_t *)buf->ptr + at, n);
    return k < 0 ? UINT64_MAX : (uint64_t)k;
}
uint64_t ki_os_write(region *b, uint64_t fd, const fat *buf, uint64_t at, uint64_t n) {
    (void)b;
    if (at > buf->len || n > buf->len - at) return UINT64_MAX;
    ssize_t k = write((int)fd, buf->ptr + at, n);
    return k < 0 ? UINT64_MAX : (uint64_t)k;
}
void ki_os_close(uint64_t fd) { close((int)fd); }
uint64_t ki_os_rm(region *p, const fat *path) {
    (void)p;
    if (!memchr(path->ptr, 0, path->len)) return UINT64_MAX;
    return unlink((const char *)path->ptr) == 0 ? 0 : UINT64_MAX;
}
/* (os-exec fd from): the program becomes the one in the open file fd, with the arguments from from - 1 on */
extern char **environ;
uint64_t ki_os_exec(uint64_t fd, uint64_t from) {
    if (from == 0 || from > (uint64_t)ki_argc) return UINT64_MAX;
    fexecve((int)fd, ki_argv + from - 1, environ);
    return UINT64_MAX;
}
void ki_os_exit(uint64_t code) { exit((int)code); }
void ki_os_put(uint64_t c) { uint8_t b = (uint8_t)c; if (write(2, &b, 1) < 0) return; }

/* printing externs (as in mod rt of old/rust/src/compile.rs):
 *   (extern print-u64 :in ((x u64)) :out (u unit) :eff (io)), print-i64 the same with i64,
 *   (extern print-str :rgn (p) :in ((s (& p str))) :out (u unit) :eff (io)); each prints a newline after */
static void ki_out(const void *p, size_t n) { /* unbuffered, so it keeps its order with os-write */
    for (size_t off = 0; off < n;) { ssize_t w = write(1, (const char *)p + off, n - off); if (w <= 0) return; off += (size_t)w; }
}
void ki_print_u64(uint64_t x) { char b[32]; int n = snprintf(b, sizeof b, "%llu\n", (unsigned long long)x); ki_out(b, (size_t)n); }
void ki_print_i64(int64_t x) { char b[32]; int n = snprintf(b, sizeof b, "%lld\n", (long long)x); ki_out(b, (size_t)n); }
void ki_print_str(region *p, const fat *s) { (void)p; ki_out(s->ptr, s->len); ki_out("\n", 1); }

/* Sockets (TCP, IPv4): a socket with SO_REUSEADDR; bind to the sockaddr_in whose first 8 bytes are sa, then listen;
 * accept. Each gives UINT64_MAX when it fails. */
uint64_t ki_os_sock(void) {
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) return UINT64_MAX;
    int one = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    return (uint64_t)fd;
}
uint64_t ki_os_serve(uint64_t fd, uint64_t sa) {
    signal(SIGPIPE, SIG_IGN); /* a write to a connection that is gone is an error, not the end of the program */
    uint8_t a[16] = {0};
    memcpy(a, &sa, 8);
    if (bind((int)fd, (const struct sockaddr *)a, 16) < 0 || listen((int)fd, 128) < 0) return UINT64_MAX;
    return 0;
}
uint64_t ki_os_take(uint64_t fd) {
    int c = accept((int)fd, NULL, NULL);
    return c < 0 ? UINT64_MAX : (uint64_t)c;
}

/* Numbers with a point (see old/rust/src/compile.rs): the bits, sqrt and fma as one instruction each, so that no libm is needed;
   on x86-64 fma needs FMA3 */
uint64_t ki_f64_bits(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
double ki_bits_f64(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
uint32_t ki_f32_bits(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
float ki_bits_f32(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
#if defined(__x86_64__)
double ki_f64_sqrt(double x) { __asm__("sqrtsd %1, %0" : "=x"(x) : "x"(x)); return x; }
float ki_f32_sqrt(float x) { __asm__("sqrtss %1, %0" : "=x"(x) : "x"(x)); return x; }
double ki_f64_fma(double a, double b, double c) { __asm__("vfmadd213sd %2, %1, %0" : "+x"(a) : "x"(b), "x"(c)); return a; }
float ki_f32_fma(float a, float b, float c) { __asm__("vfmadd213ss %2, %1, %0" : "+x"(a) : "x"(b), "x"(c)); return a; }
#elif defined(__aarch64__)
double ki_f64_sqrt(double x) { __asm__("fsqrt %d0, %d1" : "=w"(x) : "w"(x)); return x; }
float ki_f32_sqrt(float x) { __asm__("fsqrt %s0, %s1" : "=w"(x) : "w"(x)); return x; }
double ki_f64_fma(double a, double b, double c) { double r; __asm__("fmadd %d0, %d1, %d2, %d3" : "=w"(r) : "w"(a), "w"(b), "w"(c)); return r; }
float ki_f32_fma(float a, float b, float c) { float r; __asm__("fmadd %s0, %s1, %s2, %s3" : "=w"(r) : "w"(a), "w"(b), "w"(c)); return r; }
#elif defined(__riscv)
double ki_f64_sqrt(double x) { __asm__("fsqrt.d %0, %1" : "=f"(x) : "f"(x)); return x; }
float ki_f32_sqrt(float x) { __asm__("fsqrt.s %0, %1" : "=f"(x) : "f"(x)); return x; }
double ki_f64_fma(double a, double b, double c) { double r; __asm__("fmadd.d %0, %1, %2, %3" : "=f"(r) : "f"(a), "f"(b), "f"(c)); return r; }
float ki_f32_fma(float a, float b, float c) { float r; __asm__("fmadd.s %0, %1, %2, %3" : "=f"(r) : "f"(a), "f"(b), "f"(c)); return r; }
#endif
/* (map-file r fd off n): the n bytes of file fd from off, mapped privately; NULL if the file is shorter or mmap fails */
/* (dot a b): four lanes, lane k the sum of a[i] b[i] for i = k mod 4 below n - n mod 4 (each product rounded, then
   added: no fused multiply-add), then (s0 + s1) + (s2 + s3), then the rest one by one, as in every implementation */
#ifdef __clang__
#pragma clang fp contract(off)
#endif
__attribute__((optimize("fp-contract=off")))
float ki_dot(const float *a, const float *b, uint64_t n) {
    uint64_t m = n - n % 4;
    float s[4] = {0.0f, 0.0f, 0.0f, 0.0f};
    for (uint64_t i = 0; i < m; i += 4)
        for (int k = 0; k < 4; k++) { volatile float p = a[i + k] * b[i + k]; s[k] += p; }
    float r = (s[0] + s[1]) + (s[2] + s[3]);
    for (uint64_t i = m; i < n; i++) { volatile float p = a[i] * b[i]; r += p; }
    return r;
}
uint8_t *ki_map_file(uint64_t fd, uint64_t off, uint64_t n) {
    struct stat st;
    if (n == 0 || fd > 0x7fffffff || fstat((int)fd, &st) != 0) return NULL;
    if (off > (uint64_t)st.st_size || (uint64_t)st.st_size - off < n) return NULL;
    uint64_t pg = off & 4095;
    void *p = mmap(NULL, pg + n, PROT_READ | PROT_WRITE, MAP_PRIVATE, (int)fd, (off_t)(off - pg));
    return p == MAP_FAILED ? NULL : (uint8_t *)p + pg;
}
uint64_t ki_os_clock(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec; }
