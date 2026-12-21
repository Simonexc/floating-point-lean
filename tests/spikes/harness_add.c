// qemu sanity harness for kernels/spike_add/add.o (links the committed object unchanged).
// Reads 'aaaaaaaa bbbbbbbb' hex lines; clears FPSR, calls add(a,b), prints 'rrrrrrrr ff' (result, FPSR[7:0]).
#include <stdint.h>
#include <stdio.h>
#include <string.h>
float add(float, float);
int main(void) {
  uint64_t fpcr; __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  if (fpcr != 0) { fprintf(stderr, "FPCR=%llx\n", (unsigned long long)fpcr); return 2; }
  unsigned a, b;
  while (scanf("%x %x", &a, &b) == 2) {
    float fa, fb; memcpy(&fa, &a, 4); memcpy(&fb, &b, 4);
    __asm__ volatile("msr fpsr, xzr");
    float fr = add(fa, fb);
    uint64_t fpsr; __asm__ volatile("mrs %0, fpsr" : "=r"(fpsr));
    uint32_t r; memcpy(&r, &fr, 4);
    printf("%08x %02llx\n", r, (unsigned long long)(fpsr & 0xff));
  }
  return 0;
}
