#include <stddef.h>
float sum(const float *x, size_t n) {
  float s = 0.0f;
  for (size_t i = 0; i < n; i++) s += x[i];
  return s;
}
