// Hardware side of the FADD (binary32, scalar) cosim. AArch64 Linux only.
// Reads 'aaaaaaaa bbbbbbbb' hex lines on stdin; for each, clears FPSR, executes `fadd s0, s1, s2`
// with the default FPCR (RNE, FZ=0, DN=0), and prints 'rrrrrrrr ff' = result bits and FPSR[7:0].
#include <stdint.h>
#include <stdio.h>
#include <string.h>

int main(void) {
  uint64_t fpcr;
  __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  if (fpcr != 0) { fprintf(stderr, "unexpected FPCR=%llx\n", (unsigned long long)fpcr); return 2; }
  unsigned a, b;
  while (scanf("%x %x", &a, &b) == 2) {
    float fa, fb, fr; uint32_t r; uint64_t fpsr;
    memcpy(&fa, &a, 4); memcpy(&fb, &b, 4);
    __asm__ volatile("msr fpsr, xzr\n\t"
                     "fadd %s0, %s2, %s3\n\t"
                     "mrs %1, fpsr"
                     : "=w"(fr), "=r"(fpsr) : "w"(fa), "w"(fb));
    memcpy(&r, &fr, 4);
    printf("%08x %02llx\n", r, (unsigned long long)(fpsr & 0xff));
  }
  return 0;
}
