// Hardware side of the FP instruction cosim (tests/fp_cosim/README.md). AArch64 Linux with SVE.
// Build: gcc -O2 -march=armv8-a+sve -o hw hw.c
// Usage: hw FORM < cases     (case lines from gen.c)
// For each case: loads V0, V1, V2 and P1, clears FPSR, executes exactly one instruction
//   fadd_s   fadd  s0, s1, s2              (0x1e222820)
//   fadd_4s  fadd  v0.4s, v1.4s, v2.4s     (0x4e22d420)
//   fadda_s  fadda s0, p1, s0, z1.s        (0x65982420)
//   faddp_s  faddp s0, v1.2s               (0x7e30d820)
// with the default FPCR (checked = 0: RNE, FZ = 0, DN = 0, AH = 0) and SVE VL = 128 (set with
// prctl, checked with RDVL), and prints 'w0 w1 w2 w3 ffffffff' = the full V0 after the instruction
// (word k = lane k) and FPSR.
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/prctl.h>

#ifndef PR_SVE_SET_VL
#define PR_SVE_SET_VL 50
#endif

#define LOADS "ldr q0, [%[in]]\n\tldr q1, [%[in], #16]\n\tldr q2, [%[in], #32]\n\t"
#define RUN(INSN, EXTRA_LOAD)                                               \
  __asm__ volatile(LOADS EXTRA_LOAD "msr fpsr, xzr\n\t" INSN "\n\t"         \
                   "mrs %[f], fpsr\n\tstr q0, [%[out]]"                     \
                   : [f] "=&r"(fpsr)                                        \
                   : [in] "r"(in), [out] "r"(out)                           \
                   : "v0", "v1", "v2", "p1", "memory")

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: hw FORM\n"); return 2; }
  int form = !strcmp(argv[1], "fadd_s") ? 0 : !strcmp(argv[1], "fadd_4s") ? 1
           : !strcmp(argv[1], "fadda_s") ? 2 : !strcmp(argv[1], "faddp_s") ? 3 : -1;
  if (form < 0) { fprintf(stderr, "unknown form %s\n", argv[1]); return 2; }
  uint64_t fpcr, vl;
  __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  if (fpcr != 0) { fprintf(stderr, "unexpected FPCR=%llx\n", (unsigned long long)fpcr); return 3; }
  if (form == 2) {
    prctl(PR_SVE_SET_VL, 16);
    __asm__ volatile("rdvl %0, #1" : "=r"(vl));
    if (vl != 16) { fprintf(stderr, "SVE VL is %llu bytes, need 16\n", (unsigned long long)vl); return 4; }
  }
  uint32_t in[16] __attribute__((aligned(16))), out[4] __attribute__((aligned(16)));
  unsigned p;
  while (scanf("%x %x %x %x %x %x %x %x %x %x %x %x %x", &in[0], &in[1], &in[2], &in[3], &in[4],
               &in[5], &in[6], &in[7], &in[8], &in[9], &in[10], &in[11], &p) == 13) {
    in[12] = p & 0xffff; in[13] = in[14] = in[15] = 0;  // P1 = 2 bytes at offset 48 = 24 x PL (little endian)
    uint64_t fpsr;
    switch (form) {
      case 0: RUN("fadd s0, s1, s2", ""); break;
      case 1: RUN("fadd v0.4s, v1.4s, v2.4s", ""); break;
      case 2: RUN("fadda s0, p1, s0, z1.s", "ldr p1, [%[in], #24, mul vl]\n\t"); break;
      case 3: RUN("faddp s0, v1.2s", ""); break;
    }
    printf("%08x %08x %08x %08x %08llx\n", out[0], out[1], out[2], out[3], (unsigned long long)fpsr);
  }
  return 0;
}
