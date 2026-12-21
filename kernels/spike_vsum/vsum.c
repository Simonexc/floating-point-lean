#include <arm_neon.h>
#include <stddef.h>

/* 4-lane NEON accumulation, fixed lane fold, scalar tail. */
float vsum(const float *x, size_t n) {
  float32x4_t acc = vdupq_n_f32(0.0f);
  size_t i = 0;
  for (; i + 4 <= n; i += 4)
    acc = vaddq_f32(acc, vld1q_f32(x + i));
  float s = ((vgetq_lane_f32(acc, 0) + vgetq_lane_f32(acc, 1)) + vgetq_lane_f32(acc, 2)) +
            vgetq_lane_f32(acc, 3);
  for (; i < n; i++)
    s += x[i];
  return s;
}
