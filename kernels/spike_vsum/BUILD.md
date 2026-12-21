# spike_vsum

`vsum.c`: NEON intrinsics. A 4-lane `vaddq_f32` accumulation over `n/4` chunks, a fixed lane fold
`((l0 + l1) + l2) + l3`, then a scalar tail over the remaining `n mod 4` elements.

- Compiler: Ubuntu clang version 18.1.3 (1ubuntu1), x86-64 Ubuntu 24.04 (same as `../spike_sum`).
- Command (from `kernels/build.sh`): `clang -O2 --target=aarch64-linux-gnu -c vsum.c -o vsum.o`
- Disassembly: `vsum.o.dis` (`llvm-objdump -d -r`, LLVM 18.1.3).
- `vsum.o` sha256 `b6c873a728cf8d1ff19a58f267c4c958d2323110cbebdebfe1994b99441c29da`. `.text` is at
  0x40 and is 224 bytes (56 instructions). Symbol `vsum` = `.text+0`, size 224, no relocations.
  `tests/spikes/check_atoms.sh` checks this against `FPLean.Spikes.VSum.vsumAtom`.
- Layout:
  - `0x00–0x1c`: entry. Takes the `n < 4` path to the fold.
  - `0x20–0x38`: vector loop with `ldr q1, [x10], #16` and **`fadd v0.4s, v0.4s, v1.4s` at
    `+0x30` (word `0x4e21d400`)**.
  - `0x3c–0x54`: lane fold. `faddp s1, v0.2s` computes `l0+l1`; then `fadd s1, s2, s1` and
    `fadd s0, s0, s1`.
  - `0x58–0xc0`: an 8-way unrolled scalar tail. It is dead, because the tail count is always `< 4`.
  - `0xc4–0xd8`: the scalar tail loop.
  - `0xdc`: `ret`.
- The fold commutes operands relative to the C source: the binary computes `l2 + (l0+l1)` and
  `l3 + (...)`, not `(l0+l1) + l2`. This changes the result only when both operands are NaN,
  because the NaN payload is chosen differently. The model (`vsumModel`) follows the binary.
  qemu confirms the binary order: the C-order fold differs from the binary on 486 of 5001 arrays.
- Lean: atom `FPLean.Spikes.VSum.vsumAtom`, statement `VSumT1` (in `Spec.lean`, which is
  PROPOSED), proof `vsum_T1` (in `Proof.lean`).
