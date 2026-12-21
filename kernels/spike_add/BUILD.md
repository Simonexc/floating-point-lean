# spike_add

`float add(float a, float b) { return a + b; }` (`add.c`).

- Compiler: Ubuntu clang version 18.1.3 (1ubuntu1), package `clang-18 1:18.1.3-1ubuntu1`, on x86-64 Ubuntu 24.04.
- Command (from `kernels/build.sh`): `clang -O2 --target=aarch64-linux-gnu -c add.c -o add.o`
- Disassembly: `llvm-objdump -d -r add.o` (LLVM 18.1.3) → `add.o.dis`.
- `add.o` sha256 `aa3e431ca4b115df900fb3561a33a45abff7c63cf6515fb6ba3df7fe67368f67`; `.text` at file offset 0x40, 8 bytes:
  `fadd s0, s0, s1; ret`. Symbol `add` = `.text+0`, size 8, no `.text` relocations.
- Reproducibility: `kernels/build.sh --check` rebuilds and compares byte-for-byte.
- Lean: atom `FPLean.Spikes.Add.addAtom` splices these bytes with `include_bytes%`; statement
  `FPLean.Spikes.Add.AddT1`; proof `FPLean.Spikes.Add.add_T1`.
