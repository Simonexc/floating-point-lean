// qemu sanity harness for kernels/spike_vsum/vsum.o (links the committed object unchanged).
// Each input line: 'n x0 x1 ... x{n-1}' (hex binary32). Clears FPSR, calls vsum(x,n),
// prints 'rrrrrrrr ff' (result, FPSR[7:0]).
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stddef.h>
float vsum(const float *, size_t);
int main(void) {
  uint64_t fpcr; __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  if (fpcr != 0) { fprintf(stderr, "FPCR=%llx\n", (unsigned long long)fpcr); return 2; }
  unsigned long n;
  while (scanf("%lu", &n) == 1) {
    uint32_t *buf = malloc(4 * (n ? n : 1));
    for (unsigned long i = 0; i < n; i++) { unsigned v; if (scanf("%x", &v) != 1) return 3; buf[i] = v; }
    __asm__ volatile("msr fpsr, xzr");
    float fr = vsum((const float *)buf, n);
    uint64_t fpsr; __asm__ volatile("mrs %0, fpsr" : "=r"(fpsr));
    uint32_t r; memcpy(&r, &fr, 4);
    printf("%08x %02llx\n", r, (unsigned long long)(fpsr & 0xff));
    free(buf);
  }
  return 0;
}
