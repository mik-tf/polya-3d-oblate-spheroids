/*
 * verify_compact_cert.c: independent C99 recheck of a compact-closure certificate
 * (format "polya_3d_oblate_p4_a100") for Polya's inequality on oblate spheroids.
 *
 * Usage:   ./verify results/a100_cert_strip_1.json [more.json ...]
 * Build:   cc -std=c99 -O2 -ffp-contract=off -frounding-math -o verify verify_compact_cert.c -lm
 *
 * What it checks, in exact integer arithmetic (no floating point decisions):
 *   1. SHA-256 of the file bytes, compared with the digest recorded for the file name in
 *      sha256_a100_certs.json in the same directory, when that manifest exists.
 *   2. k range: klo^2 <= lam_floor * S^2 and khi^2 >= lam_ceil * S^2 (S = k_scale = 10^9).
 *   3. every cell [ga, gb] with centre G satisfies gamma_lo <= ga < gb <= gamma_hi,
 *      ga <= G <= gb and 0 < G < 1.
 *   4. every rectangle (cell, R1, N, K0, K1) satisfies the cell lemma:
 *        K1^3 G <= R1^3 ga S^3,   K1^3 gb^2 <= R1^3 G^2 S^3,
 *        N S^3 < C K0^3,          N < C R1^3   (margin 1 - N/(C R1^3) > 0),
 *      with C = (2/9) / PI_UP and PI_UP = 314159265358979324 / 10^17 >= pi.
 *   5. coverage: on every elementary gamma interval cut out by the cell endpoints,
 *      the union of the [K0, K1] of the rectangles whose cell contains it covers [klo, khi].
 * Decimal strings such as "0.0928..." and "18.22..." are read with strtod and then
 * used as the exact binary rationals they denote, as the generating program does.
 * No external library is needed: the program carries its own JSON reader, bignums and SHA-256.
 * License: MIT.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ------------------------------------------------------------------ SHA-256 */
static const uint32_t K256[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
#define ROR(x, n) (((x) >> (n)) | ((x) << (32 - (n))))
static void sha_block(uint32_t h[8], const unsigned char *p) {
    uint32_t w[64], a, b, c, d, e, f, g, hh, t1, t2;
    int i;
    for (i = 0; i < 16; i++)
        w[i] = ((uint32_t)p[4*i] << 24) | ((uint32_t)p[4*i+1] << 16) | ((uint32_t)p[4*i+2] << 8) | p[4*i+3];
    for (i = 16; i < 64; i++) {
        uint32_t s0 = ROR(w[i-15], 7) ^ ROR(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = ROR(w[i-2], 17) ^ ROR(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    a = h[0]; b = h[1]; c = h[2]; d = h[3]; e = h[4]; f = h[5]; g = h[6]; hh = h[7];
    for (i = 0; i < 64; i++) {
        t1 = hh + (ROR(e, 6) ^ ROR(e, 11) ^ ROR(e, 25)) + ((e & f) ^ (~e & g)) + K256[i] + w[i];
        t2 = (ROR(a, 2) ^ ROR(a, 13) ^ ROR(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
        hh = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}
static void sha256_hex(const unsigned char *m, size_t n, char out[65]) {
    uint32_t h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
    unsigned char tail[128];
    size_t i, full = n / 64 * 64, rem = n - full, tl;
    uint64_t bits = (uint64_t)n * 8;
    for (i = 0; i < full; i += 64) sha_block(h, m + i);
    memset(tail, 0, sizeof tail);
    memcpy(tail, m + full, rem);
    tail[rem] = 0x80;
    tl = (rem < 56) ? 64 : 128;
    for (i = 0; i < 8; i++) tail[tl - 1 - i] = (unsigned char)(bits >> (8 * i));
    sha_block(h, tail);
    if (tl == 128) sha_block(h, tail + 64);
    for (i = 0; i < 8; i++) sprintf(out + 8 * i, "%08x", (unsigned)h[i]);
    out[64] = 0;
}

/* ------------------------------------------------------------------ bignums (nonnegative) */
#define NL 48 /* 48 x 32 bits = 1536 bits, far above the ~700 bits needed */
typedef struct { uint32_t d[NL]; } big;
static void die(const char *msg) { fprintf(stderr, "FAIL: %s\n", msg); exit(1); }
static void b_u64(big *r, uint64_t v) { memset(r, 0, sizeof *r); r->d[0] = (uint32_t)v; r->d[1] = (uint32_t)(v >> 32); }
static void b_mul(big *r, const big *a, const big *b) {
    uint64_t acc[2 * NL];
    int i, j;
    memset(acc, 0, sizeof acc);
    for (i = 0; i < NL; i++) {
        uint64_t carry = 0;
        if (!a->d[i]) continue;
        for (j = 0; j + i < 2 * NL && j < NL; j++) {
            uint64_t t = (uint64_t)a->d[i] * b->d[j] + (acc[i + j] & 0xffffffffu) + carry;
            acc[i + j] = t & 0xffffffffu;
            carry = t >> 32;
        }
        for (j = i + NL; carry && j < 2 * NL; j++) {
            uint64_t t = acc[j] + carry;
            acc[j] = t & 0xffffffffu;
            carry = t >> 32;
        }
    }
    for (i = NL; i < 2 * NL; i++) if (acc[i]) die("bignum overflow");
    for (i = 0; i < NL; i++) r->d[i] = (uint32_t)acc[i];
}
static void b_shl(big *r, int s) {
    int w = s / 32, k = s % 32, i;
    big t;
    memset(&t, 0, sizeof t);
    for (i = NL - 1; i >= 0; i--) {
        uint64_t v = r->d[i];
        if (!v) continue;
        if (i + w + 1 >= NL && ((v << k) >> 32)) die("bignum overflow");
        if (i + w >= NL) die("bignum overflow");
        t.d[i + w] |= (uint32_t)(v << k);
        if (k && i + w + 1 < NL) t.d[i + w + 1] |= (uint32_t)(v >> (32 - k));
    }
    *r = t;
}
static int b_cmp(const big *a, const big *b) {
    int i;
    for (i = NL - 1; i >= 0; i--)
        if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1;
    return 0;
}
static void b_pow10(big *r, int n) { big t; b_u64(r, 1); b_u64(&t, 10); while (n--) b_mul(r, r, &t); }

/* nonnegative rational num/den */
typedef struct { big n, d; } rat;
static void q_mul(rat *r, const rat *a, const rat *b) { rat t; b_mul(&t.n, &a->n, &b->n); b_mul(&t.d, &a->d, &b->d); *r = t; }
static int q_cmp(const rat *a, const rat *b) { big x, y; b_mul(&x, &a->n, &b->d); b_mul(&y, &b->n, &a->d); return b_cmp(&x, &y); }
static void q_u64(rat *r, uint64_t v) { b_u64(&r->n, v); b_u64(&r->d, 1); }
static void q_dbl(rat *r, double x) { /* exact value of a nonnegative double */
    int e;
    double m;
    uint64_t mi;
    if (!(x >= 0) || isinf(x)) die("bad double");
    m = frexp(x, &e);
    mi = (uint64_t)ldexp(m, 53);
    e -= 53;
    q_u64(r, mi);
    if (e > 0) b_shl(&r->n, e);
    else if (e < 0) b_shl(&r->d, -e);
}
static void q_str(rat *r, const char *s) { /* "p/q", "p" or a decimal read as a double */
    const char *sl = strchr(s, '/');
    char *end;
    if (sl) {
        unsigned long long p = strtoull(s, &end, 10), q = strtoull(sl + 1, NULL, 10);
        if (end != sl || q == 0) die("bad fraction");
        b_u64(&r->n, p); b_u64(&r->d, q);
    } else if (strpbrk(s, ".eE")) {
        q_dbl(r, strtod(s, NULL));
    } else {
        q_u64(r, strtoull(s, NULL, 10));
    }
}

/* ------------------------------------------------------------------ minimal JSON reader */
typedef struct jv { char t; char *s; struct jv *k; struct jv *v; size_t n; } jv; /* t: o a s n l */
static const char *P;
static void ws(void) { while (*P == ' ' || *P == '\n' || *P == '\r' || *P == '\t') P++; }
static char *jstr(void) {
    const char *b;
    char *o;
    size_t n;
    if (*P != '"') die("json: string expected");
    b = ++P;
    while (*P && *P != '"') { if (*P == '\\') P++; P++; }
    if (!*P) die("json: unterminated string");
    n = (size_t)(P - b);
    o = malloc(n + 1);
    memcpy(o, b, n); o[n] = 0;
    P++;
    return o;
}
static void jparse(jv *x) {
    ws();
    memset(x, 0, sizeof *x);
    if (*P == '{' || *P == '[') {
        char close = (*P == '{') ? '}' : ']';
        size_t cap = 16;
        x->t = (*P == '{') ? 'o' : 'a';
        x->v = malloc(cap * sizeof(jv));
        if (x->t == 'o') x->k = malloc(cap * sizeof(jv));
        P++; ws();
        if (*P == close) { P++; return; }
        for (;;) {
            if (x->n == cap) {
                cap *= 2;
                x->v = realloc(x->v, cap * sizeof(jv));
                if (x->t == 'o') x->k = realloc(x->k, cap * sizeof(jv));
            }
            if (x->t == 'o') {
                ws(); x->k[x->n].t = 's'; x->k[x->n].s = jstr(); ws();
                if (*P++ != ':') die("json: colon expected");
            }
            jparse(&x->v[x->n]);
            x->n++;
            ws();
            if (*P == ',') { P++; continue; }
            if (*P == close) { P++; return; }
            die("json: bad container");
        }
    } else if (*P == '"') {
        x->t = 's'; x->s = jstr();
    } else {
        const char *b = P;
        size_t n;
        while (*P && !strchr(",]} \n\r\t", *P)) P++;
        n = (size_t)(P - b);
        if (!n) die("json: bad value");
        x->t = 'n'; x->s = malloc(n + 1); memcpy(x->s, b, n); x->s[n] = 0;
    }
}
static jv *jget(jv *o, const char *key) {
    size_t i;
    for (i = 0; i < o->n; i++) if (!strcmp(o->k[i].s, key)) return &o->v[i];
    fprintf(stderr, "FAIL: missing key %s\n", key);
    exit(1);
}
static const char *jtext(jv *x) { if (x->t != 's' && x->t != 'n') die("json: scalar expected"); return x->s; }

/* ------------------------------------------------------------------ certificate check */
typedef struct { rat ga, gb, G; int a, b; } cell_t;
typedef struct { long long k0, k1; } kiv;
static rat *PTS;
static int cmp_pts(const void *x, const void *y) { return q_cmp((const rat *)x, (const rat *)y); }
static int cmp_kiv(const void *x, const void *y) {
    const kiv *a = x, *b = y;
    if (a->k0 != b->k0) return a->k0 < b->k0 ? -1 : 1;
    return (a->k1 > b->k1) - (a->k1 < b->k1);
}
static int find_pt(const rat *v, int n) {
    int lo = 0, hi = n - 1;
    while (lo <= hi) {
        int m = (lo + hi) / 2, c = q_cmp(&PTS[m], v);
        if (!c) return m;
        if (c < 0) lo = m + 1; else hi = m - 1;
    }
    die("breakpoint not found");
    return -1;
}

static int check(const char *path) {
    FILE *f = fopen(path, "rb");
    long len;
    unsigned char *buf;
    char hex[65], side[600], rec[65];
    jv root, *cells, *rects;
    rat ga0, gb0, lf, lc, S2, S3, Cn, kq, t, u, one;
    long long klo, khi;
    cell_t *cs;
    size_t i, j, nc, nr;
    int np, npts, sidecar = 0;
    double minm = 2.0;
    kiv *tmp;
    long long *rk0, *rk1;
    int *rci;

    if (!f) { fprintf(stderr, "FAIL: cannot open %s\n", path); return 1; }
    fseek(f, 0, SEEK_END); len = ftell(f); fseek(f, 0, SEEK_SET);
    buf = malloc((size_t)len + 1);
    if (fread(buf, 1, (size_t)len, f) != (size_t)len) die("read error");
    fclose(f);
    buf[len] = 0;
    sha256_hex(buf, (size_t)len, hex);
    {
        const char *slash = strrchr(path, '/');
        const char *base = slash ? slash + 1 : path;
        size_t dl = slash ? (size_t)(slash - path + 1) : 0;
        char key[600];
        if (dl + 32 > sizeof side || strlen(base) + 8 > sizeof key) die("path too long");
        memcpy(side, path, dl);
        strcpy(side + dl, "sha256_a100_certs.json");
        f = fopen(side, "r");
        if (f) {
            static char man[65536];
            size_t ml = fread(man, 1, sizeof man - 1, f);
            const char *hit;
            fclose(f);
            man[ml] = 0;
            snprintf(key, sizeof key, "\"%s\"", base);
            hit = strstr(man, key);
            if (hit) {
                hit += strlen(key);
                while (*hit == ' ' || *hit == ':' || *hit == '\t') hit++;
                if (*hit != '"' || sscanf(hit + 1, "%64[0-9a-f]", rec) != 1 || strlen(rec) != 64) die("bad digest manifest entry");
                if (strcmp(rec, hex)) { fprintf(stderr, "FAIL: %s sha256 %s differs from recorded %s\n", path, hex, rec); return 1; }
                sidecar = 1;
            }
        }
    }

    P = (const char *)buf;
    jparse(&root);
    if (root.t != 'o') die("json: top level object expected");
    if (strcmp(jtext(jget(&root, "certificate")), "polya_3d_oblate_p4_a100")) die("unknown certificate type");
    if (strcmp(jtext(jget(&root, "k_scale")), "1000000000")) die("unexpected k_scale");
    if (strcmp(jtext(jget(&root, "C_lower")), "2/9 / 78539816339744831/25000000000000000")) die("unexpected C_lower");
    q_str(&ga0, jtext(jget(&root, "gamma_lo")));
    q_str(&gb0, jtext(jget(&root, "gamma_hi")));
    q_dbl(&lf, strtod(jtext(jget(&root, "lam_floor")), NULL));
    q_dbl(&lc, strtod(jtext(jget(&root, "lam_ceil")), NULL));
    klo = strtoll(jtext(jget(&root, "klo_e9")), NULL, 10);
    khi = strtoll(jtext(jget(&root, "khi_e9")), NULL, 10);
    if (klo <= 0 || khi <= klo) die("bad k range");

    q_u64(&S2, 1); b_pow10(&S2.n, 18);
    q_u64(&S3, 1); b_pow10(&S3.n, 27);
    /* C = (2/9) / (314159265358979324/10^17) = 2*10^17 / (9*314159265358979324) */
    b_pow10(&Cn.n, 17); { big two; b_u64(&two, 2); b_mul(&Cn.n, &Cn.n, &two); }
    { big a, b9; b_u64(&a, 314159265358979324ULL); b_u64(&b9, 9); b_mul(&Cn.d, &a, &b9); }
    q_u64(&one, 1);

    /* 2. k range covers the lambda range */
    q_u64(&kq, (uint64_t)klo); q_mul(&t, &kq, &kq); q_mul(&u, &lf, &S2);
    if (q_cmp(&t, &u) > 0) die("klo^2 > lam_floor * S^2");
    q_u64(&kq, (uint64_t)khi); q_mul(&t, &kq, &kq); q_mul(&u, &lc, &S2);
    if (q_cmp(&t, &u) < 0) die("khi^2 < lam_ceil * S^2");

    /* 3. cells */
    cells = jget(&root, "cells");
    if (cells->t != 'a' || !cells->n) die("no cells");
    nc = cells->n;
    cs = malloc(nc * sizeof(cell_t));
    PTS = malloc((2 * nc + 2) * sizeof(rat));
    np = 0;
    PTS[np++] = ga0; PTS[np++] = gb0;
    for (i = 0; i < nc; i++) {
        jv *c = &cells->v[i];
        if (c->t != 'a' || c->n != 3) die("bad cell entry");
        q_str(&cs[i].ga, jtext(&c->v[0]));
        q_str(&cs[i].gb, jtext(&c->v[1]));
        q_dbl(&cs[i].G, strtod(jtext(&c->v[2]), NULL));
        if (!(q_cmp(&ga0, &cs[i].ga) <= 0 && q_cmp(&cs[i].ga, &cs[i].gb) < 0 && q_cmp(&cs[i].gb, &gb0) <= 0))
            die("cell outside region or empty");
        if (!(q_cmp(&cs[i].ga, &cs[i].G) <= 0 && q_cmp(&cs[i].G, &cs[i].gb) <= 0)) die("cell centre outside cell");
        if (!(strtod(jtext(&c->v[2]), NULL) > 0 && q_cmp(&cs[i].G, &one) < 0)) die("cell centre not in (0,1)");
        PTS[np++] = cs[i].ga; PTS[np++] = cs[i].gb;
    }
    qsort(PTS, (size_t)np, sizeof(rat), cmp_pts);
    npts = 0;
    for (i = 0; i < (size_t)np; i++)
        if (!npts || q_cmp(&PTS[npts - 1], &PTS[i])) PTS[npts++] = PTS[i];
    if (q_cmp(&PTS[0], &ga0) || q_cmp(&PTS[npts - 1], &gb0)) die("cells leave the region");
    for (i = 0; i < nc; i++) { cs[i].a = find_pt(&cs[i].ga, npts); cs[i].b = find_pt(&cs[i].gb, npts); }

    /* 4. rectangles */
    rects = jget(&root, "rects");
    if (rects->t != 'a' || !rects->n) die("no rects");
    nr = rects->n;
    rk0 = malloc(nr * sizeof(long long)); rk1 = malloc(nr * sizeof(long long)); rci = malloc(nr * sizeof(int));
    for (i = 0; i < nr; i++) {
        jv *r = &rects->v[i];
        long long ci, N, K0, K1;
        rat R3, K13, lhs, rhs, Nq, K03;
        double R1d;
        cell_t *c;
        if (r->t != 'a' || r->n != 5) die("bad rect entry");
        ci = strtoll(jtext(&r->v[0]), NULL, 10);
        R1d = strtod(jtext(&r->v[1]), NULL);
        N = strtoll(jtext(&r->v[2]), NULL, 10);
        K0 = strtoll(jtext(&r->v[3]), NULL, 10);
        K1 = strtoll(jtext(&r->v[4]), NULL, 10);
        if (ci < 0 || (size_t)ci >= nc || N < 0 || K0 <= 0 || K1 <= 0 || !(R1d > 0)) die("bad rect fields");
        c = &cs[ci];
        q_dbl(&t, R1d); q_mul(&R3, &t, &t); q_mul(&R3, &R3, &t);
        q_u64(&kq, (uint64_t)K1); q_mul(&K13, &kq, &kq); q_mul(&K13, &K13, &kq);
        /* K1^3 G <= R1^3 ga S^3 */
        q_mul(&lhs, &K13, &c->G); q_mul(&rhs, &R3, &c->ga); q_mul(&rhs, &rhs, &S3);
        if (q_cmp(&lhs, &rhs) > 0) { fprintf(stderr, "FAIL: rect %zu: K1 condition (ga side)\n", i); return 1; }
        /* K1^3 gb^2 <= R1^3 G^2 S^3 */
        q_mul(&lhs, &K13, &c->gb); q_mul(&lhs, &lhs, &c->gb);
        q_mul(&rhs, &R3, &c->G); q_mul(&rhs, &rhs, &c->G); q_mul(&rhs, &rhs, &S3);
        if (q_cmp(&lhs, &rhs) > 0) { fprintf(stderr, "FAIL: rect %zu: K1 condition (gb side)\n", i); return 1; }
        /* N S^3 < C K0^3 */
        q_u64(&Nq, (uint64_t)N);
        q_u64(&kq, (uint64_t)K0); q_mul(&K03, &kq, &kq); q_mul(&K03, &K03, &kq);
        q_mul(&lhs, &Nq, &S3); q_mul(&rhs, &Cn, &K03);
        if (q_cmp(&lhs, &rhs) >= 0) { fprintf(stderr, "FAIL: rect %zu: K0 condition\n", i); return 1; }
        /* margin 1 - N/(C R1^3) > 0, i.e. N < C R1^3 */
        q_mul(&rhs, &Cn, &R3);
        if (q_cmp(&Nq, &rhs) >= 0) { fprintf(stderr, "FAIL: rect %zu: margin <= 0\n", i); return 1; }
        {
            long double Cl = (2.0L / 9.0L) / 3.14159265358979324L;
            double m = (double)(1.0L - (long double)N / (Cl * (long double)R1d * R1d * R1d));
            if (m < minm) minm = m;
        }
        rk0[i] = K0; rk1[i] = K1; rci[i] = (int)ci;
    }

    /* 5. coverage of every elementary gamma interval */
    tmp = malloc(nr * sizeof(kiv));
    for (j = 0; j + 1 < (size_t)npts; j++) {
        size_t m = 0, q;
        long long cur = klo;
        for (i = 0; i < nr; i++) {
            cell_t *c = &cs[rci[i]];
            if (rk0[i] <= rk1[i] && c->a <= (int)j && (int)j < c->b) { tmp[m].k0 = rk0[i]; tmp[m].k1 = rk1[i]; m++; }
        }
        qsort(tmp, m, sizeof(kiv), cmp_kiv);
        for (q = 0; q < m && cur < khi; q++) {
            if (tmp[q].k1 < cur) continue;
            if (tmp[q].k0 > cur) break;
            cur = tmp[q].k1;
        }
        if (cur < khi) { fprintf(stderr, "FAIL: elementary interval %zu not covered from k = %lld\n", j, cur); return 1; }
    }

    printf("OK %s region=%s cells=%zu rects=%zu intervals=%d min_margin=%.6e sha256=%s%s\n",
           path, jtext(jget(&root, "region")), nc, nr, npts - 1, minm, hex,
           sidecar ? " (matches recorded digest)" : " (no recorded digest)");
    return 0;
}

int main(int argc, char **argv) {
    int i, bad = 0;
    if (argc < 2) { fprintf(stderr, "usage: %s CERT.json [...]\n", argv[0]); return 2; }
    for (i = 1; i < argc; i++) bad |= check(argv[i]);
    return bad;
}
