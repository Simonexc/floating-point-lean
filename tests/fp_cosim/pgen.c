// Deterministic case generator for the program (data-path) cosim; see tests/fp_cosim/README.md.
// Integer-only portable C, byte-identical output on x86-64 and AArch64. Reuses the special values
// and random FP operand classes of gen.c.
//
// Usage: pgen NAME SEED START COUNT     (NAME from progs.txt)
// Case line (all lower-case hex, 60 fields):
//   V0..V3   16 x 8 digits (word k of Vn = bits [32k+31:32k])
//   X0..X7    8 x 16 digits (for pointer registers: offset into the 128-byte buffer)
//   SP        16 digits (offset into the buffer; used only by programs with 'sp' in PTRS)
//   P0 P1     2 x 4 digits (VL = 128: 16 predicate bits)
//   NZCV      1 digit (N = bit 3, Z = bit 2, C = bit 1, V = bit 0)
//   MEM      32 x 8 digits (the 128-byte buffer as little-endian 32-bit words)
#define main gen_main_unused
#include "gen.c"
#undef main

#define PGEN_VERSION 2

typedef struct {
  uint32_t v[16];
  uint64_t x[8];
  uint64_t sp;
  uint32_t p[2];
  uint32_t nzcv;
  uint32_t mem[32];
} pcase;

static uint64_t r64(uint64_t *s) { return splitmix64(s); }

// Interesting 64-bit operands for WHILELO (unsigned compare, element count saturation, wrap).
static const uint64_t S64[] = {
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
  0x7fffffffULL, 0x80000000ULL, 0xffffffffULL, 0x100000000ULL, 0x100000001ULL,
  0x4000000000000000ULL, 0x7ffffffffffffffdULL, 0x7ffffffffffffffeULL, 0x7fffffffffffffffULL,
  0x8000000000000000ULL, 0x8000000000000001ULL, 0x8000000000000002ULL,
  0xfffffffffffffffaULL, 0xfffffffffffffffbULL, 0xfffffffffffffffcULL,
  0xfffffffffffffffdULL, 0xfffffffffffffffeULL, 0xffffffffffffffffULL,
};
#define NS64 ((uint64_t)(sizeof S64 / sizeof S64[0]))

static uint64_t whilelo_operand(uint64_t *s) {
  uint32_t k = below(s, 100);
  if (k < 40) return S64[below(s, (uint32_t)NS64)];
  if (k < 70) return below(s, 64);
  return r64(s);
}

// 4-aligned (mostly) offset in [lo, hi].
static uint64_t off(uint64_t *s, uint32_t lo, uint32_t hi) {
  uint32_t o = lo + below(s, hi - lo + 1);
  if (below(s, 10) < 8) o &= ~3u;
  if (o < lo) o = lo;
  return o;
}

static uint32_t elem_mask(uint32_t p) {  // predicate bits of the 4 .S elements, as a 4-bit mask
  return (p & 1) | ((p >> 3) & 2) | ((p >> 6) & 4) | ((p >> 9) & 8);
}
static int highest(uint32_t m) { int h = -1; for (int e = 0; e < 4; e++) if (m >> e & 1) h = e; return h; }

static uint32_t pred_random(uint64_t *s) {
  uint32_t k = below(s, 100);
  if (k < 30) return (uint32_t)((1u << (4 * below(s, 5))) - 1) & 0x1111;  // tail length 0..4
  if (k < 60) return r32(s) & 0xffff;                                    // arbitrary bits
  if (k < 80) return 0x1111;
  return r32(s) & 0x1111;                                                // arbitrary elements
}

static void gen_pcase(const char *name, uint64_t seed, uint64_t i, pcase *c) {
  uint64_t h = 1469598103934665603ULL;
  for (const char *q = name; *q; q++) h = (h ^ (uint8_t)*q) * 1099511628211ULL;
  uint64_t s = seed * 0x100000001b3ULL ^ h ^ (i * 0x9e3779b97f4a7c15ULL);
  splitmix64(&s); splitmix64(&s);
  for (int k = 0; k < 16; k++) c->v[k] = rand_val(&s);
  for (int k = 0; k < 8; k++) c->x[k] = r64(&s);
  c->sp = 0;
  c->p[0] = r32(&s) & 0xffff; c->p[1] = r32(&s) & 0xffff;
  c->nzcv = r32(&s) & 0xf;
  for (int k = 0; k < 32; k++) c->mem[k] = rand_val(&s);

  if (!strcmp(name, "ldpq")) c->x[0] = off(&s, 0, 0x20);
  else if (!strcmp(name, "ldurq")) c->x[1] = off(&s, 0x60, 0x80);
  else if (!strcmp(name, "ldrq")) c->x[2] = off(&s, 0, 0x60);
  else if (!strcmp(name, "spq") || !strcmp(name, "spdx")) c->sp = 16 * below(&s, 3);
  else if (!strcmp(name, "scal")) {
    c->x[1] = off(&s, 0, 124); c->x[2] = off(&s, 0, 124); c->x[3] = off(&s, 0, 124);
    c->x[4] = off(&s, 0, 0x50);
  } else if (!strcmp(name, "wl") || !strcmp(name, "wlz")) {
    if (i < NS64 * NS64) { c->x[0] = S64[i / NS64]; c->x[5] = S64[i % NS64]; }
    else {
      c->x[0] = whilelo_operand(&s);
      if (below(&s, 2)) { int d = (int)below(&s, 13) - 6; c->x[5] = c->x[0] + (uint64_t)(int64_t)d; }
      else c->x[5] = whilelo_operand(&s);
    }
  } else if (!strcmp(name, "ld1w")) {
    uint32_t o, m;
    if (i < 16 * 33) {                       // every element mask at every 4-aligned offset, x0 = 0
      m = (uint32_t)(i % 16); o = 4 * (uint32_t)(i / 16);
      c->p[0] = (m & 1) | (m & 2) << 3 | (m & 4) << 6 | (m & 8) << 9;
      c->x[6] = o; c->x[0] = 0;
    } else {
      c->p[0] = pred_random(&s);
      int hi = highest(elem_mask(c->p[0]));
      o = 4 * below(&s, 33);
      uint32_t k = below(&s, 100);
      int64_t room = (124 - (int64_t)o) / 4 - hi;   // largest index keeping active lanes in buffer
      if (k < 5 || room < 0) { c->x[6] = o; c->x[0] = below(&s, 33); }      // may fault
      else if (k < 15) {                                                      // address wrap
        uint64_t idx = below(&s, (uint32_t)room + 1), m2 = below(&s, 33);
        c->x[6] = o + 4 * m2; c->x[0] = 0x4000000000000000ULL - m2 + idx;  // 4*x0 wraps to 4*idx - 4*m2
      } else { c->x[6] = o; c->x[0] = below(&s, (uint32_t)room + 1); }
    }
  } else if (!strcmp(name, "tail")) {
    uint32_t n, o;
    if (i < NPAIRS) {                        // special values, every n, data ending at the guard page
      c->v[8] = D[i / ND];
      for (int k = 0; k < 32; k++) c->mem[k] = D[(i + 7 * (uint64_t)k) % ND];
      n = (uint32_t)(i % 33); o = (i / 33) % 2 ? 0 : 128 - 4 * n;
    } else {
      n = below(&s, 33);
      o = below(&s, 2) ? 128 - 4 * n : 4 * below(&s, 33 - n);
      uint32_t prev = c->v[8];
      for (int k = 0; k < 32; k++) { c->mem[k] = rand_rel(&s, prev); prev = c->mem[k]; }
    }
    c->x[5] = n; c->x[6] = o;
  }
}

int main(int argc, char **argv) {
  if (argc == 2 && !strcmp(argv[1], "--version")) { printf("%d\n", PGEN_VERSION); return 0; }
  if (argc != 5) { fprintf(stderr, "usage: pgen NAME SEED START COUNT\n"); return 2; }
  uint64_t seed = strtoull(argv[2], 0, 10), start = strtoull(argv[3], 0, 10),
           count = strtoull(argv[4], 0, 10);
  pcase c;
  for (uint64_t i = start; i < start + count; i++) {
    gen_pcase(argv[1], seed, i, &c);
    for (int k = 0; k < 16; k++) printf("%08x ", c.v[k]);
    for (int k = 0; k < 8; k++) printf("%016llx ", (unsigned long long)c.x[k]);
    printf("%016llx %04x %04x %x", (unsigned long long)c.sp, c.p[0], c.p[1], c.nzcv);
    for (int k = 0; k < 32; k++) printf(" %08x", c.mem[k]);
    printf("\n");
  }
  return 0;
}
