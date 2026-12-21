// Driver: mimics cascade_sum's `loop` for a contiguous 1-D float32 input reduced to one value,
// called once with size0 = n, size1 = 1 (SumKernel.cpp:641-675), output pre-filled with +0 (707).
#include <cstdio>
#include <string>
#include <vector>
#include <iostream>
using namespace at::native;
int main() {
  std::string line;
  std::vector<uint32_t> bits;
  while (std::getline(std::cin, line)) {
    const char* p = line.c_str();
    while (*p && *p != ' ') p++;          // tag
    char* e;
    long n = std::strtol(p, &e, 10); p = e;
    bits.resize(n);
    for (long i = 0; i < n; i++) bits[i] = (uint32_t)std::strtoul(p, (char**)&p, 16);
    float out = 0.0f;
    if (n > 0) {
      char* data[2] = {reinterpret_cast<char*>(&out), reinterpret_cast<char*>(bits.data())};
      using ScalarLoadPolicy = CastLoadPolicy<float, float>;
      using StorePolicy = CastStoreAccumulate<float, float>;
      int64_t in_strides[2] = {4, 0};
      if (n >= Vectorized<float>::size()) {
        using VecLoadPolicy = InnerSumCastLoadPolicy<Vectorized<float>, Vectorized<float>>;
        vectorized_inner_sum<float, VecLoadPolicy, ScalarLoadPolicy, StorePolicy>(data, 0, 0, n, 1);
      } else {
        // in_strides[0] < in_strides[1] is false (4 < 0), so SumKernel.cpp:672-674 takes scalar_outer_sum
        scalar_outer_sum<float, ScalarLoadPolicy, StorePolicy>(data, in_strides, 0, n, 1);
      }
    }
    uint32_t r; std::memcpy(&r, &out, 4);
    std::printf("%08x\n", r);
  }
}
