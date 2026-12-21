// Minimal stand-ins so that excerpts of SumKernel.cpp (torch 2.16.0, commit 3136e671) compile on any
// host. Vectorized<float> is a plain LANES-wide array with lane-wise IEEE addition.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstring>
#include <type_traits>

#ifndef LANES
#define LANES 4
#endif
#define C10_RESTRICT __restrict__

namespace c10 {
struct irange_t {
  int64_t b, e;
  struct it { int64_t i; int64_t operator*() const { return i; } it& operator++() { ++i; return *this; }
              bool operator!=(const it& o) const { return i != o.i; } };
  it begin() const { return {b}; } it end() const { return {e}; }
};
inline irange_t irange(int64_t e) { return {0, std::max<int64_t>(e, 0)}; }
inline irange_t irange(int64_t b, int64_t e) { return {b, std::max(b, e)}; }
}

namespace utils {  // cpu/utils.h:136-143
template <typename T>
T CeilLog2(const T& x) {
  if (x <= 2) {
    return 1;
  }
  return static_cast<T>(std::bit_width(static_cast<uint64_t>(x) - 1));
}
}

template <typename T> struct Vectorized;
template <> struct Vectorized<float> {
  float v[LANES];
  using value_type = float;
  static constexpr int size() { return LANES; }
  Vectorized() { for (int i = 0; i < LANES; i++) v[i] = 0.0f; }
  Vectorized(float x) { for (int i = 0; i < LANES; i++) v[i] = x; }
  static Vectorized loadu(const void* p) { Vectorized r; std::memcpy(r.v, p, sizeof r.v); return r; }
  void store(float* p) const { std::memcpy(p, v, sizeof v); }
};
inline Vectorized<float> operator+(const Vectorized<float>& a, const Vectorized<float>& b) {
  Vectorized<float> r; for (int i = 0; i < LANES; i++) r.v[i] = a.v[i] + b.v[i]; return r;
}
inline Vectorized<float>& operator+=(Vectorized<float>& a, const Vectorized<float>& b) {
  a = a + b; return a;
}
