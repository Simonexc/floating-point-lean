// Hardware side of the program (data-path) cosim; see tests/fp_cosim/README.md. AArch64 + SVE Linux.
// Build: gcc -O2 -march=armv8-a+sve -o phw phw.c
// Usage: phw PROGS_TXT NAME < cases     (case lines from pgen.c)
// Copies NAME's instruction words from progs.txt (plus RET) into an executable page. For each case:
// sets V0..V3, X0..X7, P0, P1, NZCV (and SP for programs with 'sp' in PTRS) and the 128-byte buffer,
// which ends exactly at a PROT_NONE guard page; pointer registers get buffer base + offset; clears
// FPSR; calls the program; prints V0..V3, X0..X7 (pointer registers as offsets), SP offset or '-',
// P0, P1, NZCV, FPSR and the buffer, in pgen's field format (plus FPSR after NZCV).
// A SIGSEGV/SIGBUS/SIGILL during the program, or not returning within 5 s, prints 'fault'.
// Refuses to run unless FPCR = 0 and SVE VL can be set to 128 bits.
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <unistd.h>

#ifndef PR_SVE_SET_VL
#define PR_SVE_SET_VL 50
#endif

typedef struct {
  uint32_t v[16];   // 0
  uint16_t p[2];    // 64, 66
  uint16_t pad[6];  // 68
  uint64_t x[8];    // 80
  uint64_t nzcv;    // 144
  uint64_t sp;      // 152 (0: do not switch SP)
  uint64_t fpsr;    // 160
  uint64_t pad2;
} __attribute__((aligned(16))) ctx_t;

static sigjmp_buf env;
static void on_fault(int sig) { (void)sig; siglongjmp(env, 1); }

static void run(ctx_t *c, void *code) {
  __asm__ volatile(
    "mov x19, %[c]\n\t"
    "mov x10, %[code]\n\t"
    "ldp q0, q1, [x19]\n\t"
    "ldp q2, q3, [x19, #32]\n\t"
    "ldr p0, [x19, #32, mul vl]\n\t"   // 64 = 32 x PL (PL = 2 bytes at VL = 128)
    "ldr p1, [x19, #33, mul vl]\n\t"   // 66
    "ldp x0, x1, [x19, #80]\n\t"
    "ldp x2, x3, [x19, #96]\n\t"
    "ldp x4, x5, [x19, #112]\n\t"
    "ldp x6, x7, [x19, #128]\n\t"
    "ldr x9, [x19, #144]\n\t"
    "msr nzcv, x9\n\t"
    "mov x20, sp\n\t"
    "ldr x9, [x19, #152]\n\t"
    "cbz x9, 1f\n\t"
    "mov sp, x9\n"
    "1:\n\t"
    "msr fpsr, xzr\n\t"
    "blr x10\n\t"
    "mrs x9, nzcv\n\t"
    "str x9, [x19, #144]\n\t"
    "mrs x9, fpsr\n\t"
    "str x9, [x19, #160]\n\t"
    "mov x9, sp\n\t"
    "str x9, [x19, #152]\n\t"
    "mov sp, x20\n\t"
    "stp x0, x1, [x19, #80]\n\t"
    "stp x2, x3, [x19, #96]\n\t"
    "stp x4, x5, [x19, #112]\n\t"
    "stp x6, x7, [x19, #128]\n\t"
    "stp q0, q1, [x19]\n\t"
    "stp q2, q3, [x19, #32]\n\t"
    "str p0, [x19, #32, mul vl]\n\t"
    "str p1, [x19, #33, mul vl]\n\t"
    :
    : [c] "r"(c), [code] "r"(code)
    : "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x9", "x10", "x19", "x20", "x30",
      "v0", "v1", "v2", "v3", "p0", "p1", "cc", "memory");
}

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: phw PROGS_TXT NAME\n"); return 2; }
  uint64_t fpcr, vl;
  __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  if (fpcr != 0) { fprintf(stderr, "unexpected FPCR=%llx\n", (unsigned long long)fpcr); return 3; }
  prctl(PR_SVE_SET_VL, 16);
  __asm__ volatile("rdvl %0, #1" : "=r"(vl));
  if (vl != 16) { fprintf(stderr, "SVE VL is %llu bytes, need 16\n", (unsigned long long)vl); return 4; }

  // Program words from progs.txt.
  FILE *pf = fopen(argv[1], "r");
  if (!pf) { perror(argv[1]); return 2; }
  char line[4096], ptrs[256] = "";
  uint32_t words[256]; int nw = -1;
  while (fgets(line, sizeof line, pf)) {
    if (line[0] == '#' || line[0] == '\n') continue;
    char nm[64]; unsigned long long cases; int pos;
    if (sscanf(line, "%63s %llu %255s%n", nm, &cases, ptrs, &pos) != 3 || strcmp(nm, argv[2])) continue;
    nw = 0; char *q = line + pos; unsigned w; int adv;
    while (nw < 255 && sscanf(q, "%x%n", &w, &adv) == 1) { words[nw++] = w; q += adv; }
    break;
  }
  fclose(pf);
  if (nw <= 0) { fprintf(stderr, "program %s not found\n", argv[2]); return 2; }
  words[nw++] = 0xd65f03c0;  // ret
  int isptr[9] = {0};        // x0..x7, sp
  for (char *t = strtok(ptrs, ","); t; t = strtok(0, ","))
    if (!strcmp(t, "sp")) isptr[8] = 1; else if (t[0] == 'x') isptr[atoi(t + 1)] = 1;

  long pg = sysconf(_SC_PAGESIZE);
  void *code = mmap(0, pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  memcpy(code, words, 4 * (size_t)nw);
  __builtin___clear_cache((char *)code, (char *)code + 4 * nw);
  mprotect(code, pg, PROT_READ | PROT_EXEC);
  char *area = mmap(0, 3 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  mprotect(area + 2 * pg, pg, PROT_NONE);
  uint8_t *buf = (uint8_t *)area + 2 * pg - 128;   // 128-byte buffer ending at the guard page
  uint64_t base = (uint64_t)(uintptr_t)buf;

  static char altstack[1 << 16];
  stack_t ss = { .ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0 };
  sigaltstack(&ss, 0);
  struct sigaction sa; memset(&sa, 0, sizeof sa);
  sa.sa_handler = on_fault; sa.sa_flags = SA_ONSTACK | SA_NODEFER;
  sigaction(SIGSEGV, &sa, 0); sigaction(SIGBUS, &sa, 0); sigaction(SIGILL, &sa, 0);
  sigaction(SIGALRM, &sa, 0);  // a non-terminating program is reported as 'fault' (model: fuel)

  static ctx_t c;
  unsigned long long x[8], sp; unsigned p0, p1, nz, mem[32];
  for (;;) {
    int ok = 1;
    for (int k = 0; k < 16 && ok; k++) ok = scanf("%x", &c.v[k]) == 1;
    for (int k = 0; k < 8 && ok; k++) ok = scanf("%llx", &x[k]) == 1;
    if (ok) ok = scanf("%llx %x %x %x", &sp, &p0, &p1, &nz) == 4;
    for (int k = 0; k < 32 && ok; k++) ok = scanf("%x", &mem[k]) == 1;
    if (!ok) break;
    for (int k = 0; k < 8; k++) c.x[k] = isptr[k] ? base + x[k] : x[k];
    c.sp = isptr[8] ? base + sp : 0;
    c.p[0] = (uint16_t)p0; c.p[1] = (uint16_t)p1;
    c.nzcv = (uint64_t)nz << 28;
    memcpy(buf, mem, 128);
    if (sigsetjmp(env, 1)) { alarm(0); printf("fault\n"); continue; }
    alarm(5);
    run(&c, code);
    alarm(0);
    for (int k = 0; k < 16; k++) printf("%08x ", c.v[k]);
    for (int k = 0; k < 8; k++)
      printf("%016llx ", (unsigned long long)(isptr[k] ? c.x[k] - base : c.x[k]));
    if (isptr[8]) printf("%016llx ", (unsigned long long)(c.sp - base)); else printf("- ");
    memcpy(mem, buf, 128);
    printf("%04x %04x %x %08llx", c.p[0], c.p[1], (unsigned)(c.nzcv >> 28) & 0xf,
           (unsigned long long)c.fpsr);
    for (int k = 0; k < 32; k++) printf(" %08x", mem[k]);
    printf("\n");
  }
  return 0;
}
