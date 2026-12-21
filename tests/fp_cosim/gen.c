// Deterministic case generator for the FP instruction cosim (tests/fp_cosim/README.md).
// Portable C (integer arithmetic only): the same source compiled on x86-64 (model side) and on
// AArch64 (hardware side) prints byte-identical case lines.
//
// Usage: gen FORM SEED START COUNT
//   FORM  one of fadd_s fadd_4s fadda_s faddp_s
//   prints cases START .. START+COUNT-1, one per line:
//     v0w0 v0w1 v0w2 v0w3 v1w0 .. v1w3 v2w0 .. v2w3 p
//   = initial V0, V1, V2 as four 32-bit words each (word k = bits [32k+31:32k], i.e. lane k)
//   and the 16-bit predicate P1 (bit j = predicate bit j), all lower-case hex.
// Case i < ndirected(FORM) is a TestFloat-style directed case; the rest are seeded random.
// Every case is a pure function of (FORM, SEED, i), so chunks can be generated independently.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GEN_VERSION 2

// Special binary32 classes: signed zeros, min/max subnormal, min normal, +-1, ties around 1 and
// 2^24, odd/even significands, max finite and neighbours, infinities, quiet and signalling NaNs
// with distinct payloads.
static const uint32_t D[] = {
  0x00000000, 0x80000000,              // +0, -0
  0x00000001, 0x80000001,              // +-min subnormal
  0x00000002, 0x00000003,              // 2, 3 x min subnormal
  0x00400000, 0x80400000,              // mid subnormal
  0x007fffff, 0x807fffff,              // +-max subnormal
  0x00800000, 0x80800000,              // +-min normal
  0x00800001, 0x01000000,              // min normal + ulp, 2 x min normal
  0x3f800000, 0xbf800000,              // +-1
  0x3f800001, 0xbf800001,              // +-(1 + 2^-23)
  0x3fc00000, 0x40400000,              // 1.5, 3
  0x33800000, 0xb3800000,              // +-2^-24  (1 + 2^-24 is a tie, rounds to even 1)
  0x33800001, 0x33000000,              // 2^-24 (1 + 2^-23), 2^-25
  0x34000000, 0x337fffff,              // 2^-23, just below 2^-24
  0x4b800000, 0xcb800000,              // +-2^24
  0x4b800001, 0x3f800002,              // 2^24 + 2 (odd significand), 1 + 2^-22
  0x4b7fffff, 0xcb7fffff,              // +-(2^24 - 1)
  0x7f7fffff, 0xff7fffff,              // +-max finite
  0x7f7ffffe, 0x7f000000,              // max finite - ulp, 2^127
  0x73800000, 0xf3800000,              // +-2^104 (one full ulp of max finite; the overflow tie is max + 2^103)
  0x73800001, 0x7effffff,              // just above 2^104, just below 2^127
  0x7f800000, 0xff800000,              // +-inf
  0x7fc00000, 0xffc00000,              // default qNaN, negative qNaN
  0x7fc12345, 0xffd5a5a5,              // qNaN payloads
  0x7f812345, 0xff800001,              // sNaN payloads
  0x7fa00000, 0x7f800001,              // sNaN payloads
};
#define ND ((uint64_t)(sizeof D / sizeof D[0]))
#define NPAIRS (ND * ND)

// Predicate patterns for FADDA (VL = 128: four .S elements, predicate bits 0, 4, 8, 12).
static const uint32_t T[] = {
  0x1111,  // all true (ptrue p.s)
  0x0000,  // all false
  0x0001, 0x0011, 0x0111,  // whilelo-style prefixes
  0x1000, 0x0101, 0x1010, 0x0110,
  0xffff,  // all true with non-element bits set (ignored by ASL)
  0xeeee,  // all false with non-element bits set
  0x1fe3,  // mixed
};
#define NT ((uint64_t)(sizeof T / sizeof T[0]))

static uint64_t splitmix64(uint64_t *x) {
  uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static uint32_t r32(uint64_t *x) { return (uint32_t)(splitmix64(x) >> 32); }
static uint32_t below(uint64_t *x, uint32_t n) { return (uint32_t)((splitmix64(x) >> 33) % n); }

static uint32_t mk(uint32_t sign, uint32_t exp, uint32_t frac) {
  return (sign << 31) | ((exp & 0xff) << 23) | (frac & 0x7fffff);
}

// Random sign, exponent in [e0, e0 + span), random fraction & fmask. The draws are sequenced
// explicitly: C leaves the evaluation order of function arguments unspecified, and x86-64 and
// AArch64 compilers do differ.
static uint32_t rmk(uint64_t *x, uint32_t e0, uint32_t span, uint32_t fmask) {
  uint32_t sign = r32(x) & 1;
  uint32_t exp = e0 + below(x, span);
  uint32_t frac = r32(x) & fmask;
  return mk(sign, exp, frac);
}

// One random binary32 operand, mixing classes.
static uint32_t rand_val(uint64_t *x) {
  uint32_t k = below(x, 100);
  if (k < 35) return r32(x);                                      // uniform bits
  if (k < 50) return D[below(x, (uint32_t)ND)];                    // special values
  if (k < 62) return rmk(x, 0, 3, 0x7fffff);          // subnormal / near min normal
  if (k < 72) return rmk(x, 252, 3, 0x7fffff);    // near overflow
  if (k < 86) return rmk(x, 120, 15, 0x7fffff);   // around 1
  return rmk(x, 1, 254, 0x7f0000);     // short significands (exact sums)
}

// Second operand related to the first: cancellation, ties and near-ties.
static uint32_t rand_rel(uint64_t *x, uint32_t a) {
  uint32_t ea = (a >> 23) & 0xff, sign = r32(x) & 1, k = below(x, 100);
  if (k < 30) return rand_val(x);
  if (k < 60) {                                                   // close exponents
    int e = (int)ea + (int)below(x, 5) - 2; if (e < 0) e = 0; if (e > 254) e = 254;
    uint32_t f = (k < 45) ? (a + below(x, 9) - 4) : r32(x);       // nearly equal magnitudes
    return mk(sign, (uint32_t)e, f);
  }
  if (k < 85) {                                                   // half-ulp region: ties
    int e = (int)ea - 24 - (int)below(x, 2); if (e < 0) e = 0;
    uint32_t f = below(x, 4) == 0 ? 0 : (below(x, 2) ? r32(x) : (r32(x) & 0x400001));
    return mk(sign, (uint32_t)e, f);
  }
  return a ^ 0x80000000u ^ (below(x, 2) ? 1u : 0u);              // exact / near cancellation
}

static uint64_t ndirected(int form) {
  switch (form) {
    case 0: case 3: return NPAIRS;          // all ordered pairs of D
    case 1: return 4 * ((NPAIRS + 3) / 4);  // pairs packed 4 per vector, each in every lane
    case 2: return NPAIRS * NT;             // acc x element pairs x predicate patterns
  }
  return 0;
}

// v[0..3] = V0, v[4..7] = V1, v[8..11] = V2, v[12] = P1 (16 bits).
static void gen_case(int form, uint64_t seed, uint64_t i, uint32_t v[13]) {
  uint64_t x = seed * 0x100000001b3ULL ^ ((uint64_t)form << 56) ^ i;
  splitmix64(&x); splitmix64(&x);
  for (int k = 0; k < 12; k++) v[k] = r32(&x);    // garbage in every word not used as an operand
  v[12] = r32(&x) & 0xffff;
  uint64_t nd = ndirected(form);
  if (i < nd) {
    switch (form) {
      case 0: v[4] = D[i / ND]; v[8] = D[i % ND]; break;           // fadd s0, s1, s2
      case 3: v[4] = D[i / ND]; v[5] = D[i % ND]; break;           // faddp s0, v1.2s
      case 1: {                                                    // fadd v0.4s, v1.4s, v2.4s
        uint64_t groups = nd / 4, rot = i / groups, g = i % groups;
        for (int l = 0; l < 4; l++) {
          uint64_t q = (4 * g + ((l + rot) % 4)) % NPAIRS;
          v[4 + l] = D[q / ND]; v[8 + l] = D[q % ND];
        }
        break;
      }
      case 2: {                                                    // fadda s0, p1, s0, z1.s
        // Directed: the pair (accumulator, element) is the FIRST addition FADDA performs. The element
        // goes into the first active lane of predicate pattern T[t] (bits 0, 4, 8, 12); for patterns
        // with no active lane it goes into lane (q + t) % 4 (FADDA then returns the accumulator).
        uint64_t q = i % NPAIRS, t = i / NPAIRS, pos = (q + t) % 4;
        for (int l = 3; l >= 0; l--) if (T[t] >> (4 * l) & 1) pos = (uint64_t)l;
        v[0] = D[q / ND];
        for (int l = 0; l < 4; l++) v[4 + l] = D[(q + 7 * (uint64_t)l + 3 * t) % ND];
        v[4 + pos] = D[q % ND];
        v[12] = T[t];
        break;
      }
    }
    return;
  }
  switch (form) {
    case 0: v[4] = rand_val(&x); v[8] = rand_rel(&x, v[4]); break;
    case 3: v[4] = rand_val(&x); v[5] = rand_rel(&x, v[4]); break;
    case 1: for (int l = 0; l < 4; l++) { v[4 + l] = rand_val(&x); v[8 + l] = rand_rel(&x, v[4 + l]); } break;
    case 2: {
      v[0] = rand_val(&x);
      uint32_t prev = v[0];
      for (int l = 0; l < 4; l++) { v[4 + l] = rand_rel(&x, prev); prev = v[4 + l]; }
      uint32_t k = below(&x, 100);
      if (k < 40) v[12] = r32(&x) & 0xffff;                        // arbitrary predicate bits
      else if (k < 70) v[12] = (uint32_t)((1u << (4 * below(&x, 5))) - 1) & 0x1111; // whilelo prefix
      else if (k < 90) v[12] = 0x1111;
      else v[12] = 0;
      break;
    }
  }
}

static int form_of(const char *s) {
  if (!strcmp(s, "fadd_s")) return 0;
  if (!strcmp(s, "fadd_4s")) return 1;
  if (!strcmp(s, "fadda_s")) return 2;
  if (!strcmp(s, "faddp_s")) return 3;
  return -1;
}

int main(int argc, char **argv) {
  if (argc == 2 && !strcmp(argv[1], "--version")) { printf("%d\n", GEN_VERSION); return 0; }
  if (argc == 3 && !strcmp(argv[1], "--ndirected")) {
    int f = form_of(argv[2]); if (f < 0) return 2;
    printf("%llu\n", (unsigned long long)ndirected(f)); return 0;
  }
  if (argc != 5) { fprintf(stderr, "usage: gen FORM SEED START COUNT\n"); return 2; }
  int form = form_of(argv[1]);
  if (form < 0) { fprintf(stderr, "unknown form %s\n", argv[1]); return 2; }
  uint64_t seed = strtoull(argv[2], 0, 10), start = strtoull(argv[3], 0, 10),
           count = strtoull(argv[4], 0, 10);
  uint32_t v[13];
  for (uint64_t i = start; i < start + count; i++) {
    gen_case(form, seed, i, v);
    printf("%08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %08x %04x\n",
           v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12]);
  }
  return 0;
}
