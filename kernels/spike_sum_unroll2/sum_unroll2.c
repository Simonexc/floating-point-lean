#include <stddef.h>
/* Proof-repair variant of kernels/spike_sum/sum.c: identical except for one unroll pragma. */
float sum(const float *x, size_t n) {
  float s = 0.0f;
#pragma clang loop unroll_count(2)
  for (size_t i = 0; i < n; i++) s += x[i];
  return s;
}
