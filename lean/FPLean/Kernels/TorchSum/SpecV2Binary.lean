-- STATUS: PROPOSED (not approved)
import FPLean.Kernels.TorchSum.SpecV2Superseded

/-!
# Binary-level contract v2 (proposed; Phase 2 target vocabulary)

Moved unchanged (same names, namespace and bodies) from `SpecV2.lean` at Checkpoint 1, so that
`SpecV2.lean` holds only approved declarations (`reports/decisions/2026-12-22-checkpoint1.md`,
decision 4: the binary-level statements are not approved yet).
-/

set_option autoImplicit false

namespace FPLean.TorchSum.V2

open FPLean.Bridge FPLean.Lemmas

/-! ## Binary-level contract v2 (Phase 2+), trusted vocabulary only

Binary: `vectorized_inner_sum<float, …>(char* data[2], int64 outer_stride, int64 out_stride,
int64 size0, int64 size1)` of the torch 2.16.0 aarch64 wheel (`kernels/torch_sum/wheel/`):
SVE128 `0x33dc3b0`, `0x5c4` bytes; DEFAULT `0x4fc2720`, `0x588` bytes.

Register and memory facts read from the disassembly (`vis_float_SVE128.s`; DEFAULT has the same shape):
* `x4 = size1`: `cmp x4, #0; b.gt` (signed) at entry, `cmp x16, x4; b.ne` closes the row loop after the
  store. With `x4 = 1` exactly one row is summed.
* `x0 = data`: `ldp x14, x17, [x0]` reads `out = data[0]`, `in = data[1]` (16 bytes, read only).
* `x1` (outer stride) and `x2` (out stride) are only added to the row pointers *after* the row's
  load/store (`add x9, x9, x1`, `add x8, x8, x1`, `add x14, x14, x2`) and never dereferenced when
  `x4 = 1`, so they are unconstrained.
* `x3 = size0 = n` is used with signed arithmetic (`cmp x3, #0; csel`/`asr` for `⌊n/32⌋`, `⌊n/4⌋`;
  `cmp x3, x5` signed); byte offsets up to `4n` are formed (`lsl x8, x7, #7` = `128·⌊n/32⌋`,
  `lsl x5, x0, #2`). `4 ≤ n < 2^61` keeps `n` positive as an `int64` and `4n < 2^63`. Some
  intermediates wrap (`lsr x13, x5, #1` with `x5 = ⌊n/4⌋ - 2 - 8⌊n/32⌋`, which is `-1` or `-2` when
  there is no vector-tail step), but the loop bound built from them (`add x5, x13, x9` at
  `0x33dc6d4`) is only used behind the guard `cmp x15, x19; b.le` (`0x33dc73c`). That this bound is
  sufficient is a Phase 2 proof obligation, not a proved fact.
* The store is `ldr s3, [x14]; … fadd s0, s3, s0; str s0, [x14]` (SVE128 `0x33dc7c0`-`0x33dc808`;
  DEFAULT `ldr s2, [x16]; … fadd s0, s2, s0; str s0, [x16]`, `0x4fc2afc`-`0x4fc2b48`): the kernel
  **accumulates** `*out ← *out + inner` (operand order `*out` first). The caller's `*out = +0` (`fill_(0)`, `SK:707`)
  is therefore not needed for safety; v2 takes any initial `o` and specifies `o + Σxᵢ`.
* Frame: SVE128 `stp x29, x30, [sp, #-0xb0]!` (176 bytes); DEFAULT `stp x29, x30, [sp, #-0xa0]!`
  (160 bytes). Leaf functions, no calls.

**Address-space realisability (S2).** `subroutineOkExt` includes AlphaProof Code's
`WellFormedEntry`, whose `UserVaMapped` puts every mapped byte below `2^48`. The `4n` input bytes are
mapped and (by the no-wrap condition) occupy `[in, in + 4n)`, so a satisfiable precondition has
`in + 4n ≤ 2^48`, so `n ≤ 2^46` (proved: `Proofs/RealisableV2.lean`, `visPre_input_below_2pow48`,
`visPre_n_le_2pow46`; `n < 2^46` once the disjoint output word is counted, not formalised). For larger
`n` the statement is vacuously true. The formal bound `visMaxN = 2^61` is the one justified by the
binary's signed arithmetic; the effective domain is `4 ≤ n < 2^46`. -/

section Binary

open Arm64
open scoped Specs.Dsl

/-- The cumulative exception bits a binary32 `FADD` (vector, scalar or `FADDA` element) can set with
`FPCR = 0`: `IOC | OFC | UFC | IXC` (`0x1D`). Not `DZC` (no division), not `IDC` (`FZ = 0`), and no
other FPSR bit (`QC`, AArch32 `NZCV`). -/
def fpsrExcMask : BitVec 32 := fpsrIOC ||| fpsrOFC ||| fpsrUFC ||| fpsrIXC

/-- **FPSR policy of the contract**: FPSR only gains cumulative exception bits among
`IOC, OFC, UFC, IXC`; nothing is cleared. (Which bits are set is versioned T1.) -/
def FpsrPost (s0 sf : State) : Prop :=
  ∃ f : BitVec 32, f &&& ~~~fpsrExcMask = 0#32 ∧ sf.fpsr = s0.fpsr ||| f

/-- Bound on `n` from the binary's signed arithmetic (see above). -/
def visMaxN : ℕ := 2 ^ 61

/-- Stack bytes used by the SVE128 binary (`stp x29, x30, [sp, #-0xb0]!` at `0x33dc3d0`). -/
def visStackSVE128 : ℕ := 176

/-- Stack bytes used by the DEFAULT binary (`stp x29, x30, [sp, #-0xa0]!` at `0x4fc2740`). -/
def visStackDEFAULT : ℕ := 160

/-- `code` is loaded at `entry`: each byte mapped `Perm.rx`, not lazily freed, with that value
(as v1). -/
def VisCodeAt (code : List (BitVec 8)) (entry : BitVec 64) (m : Memory) : Prop :=
  ∀ i (hi : i < code.length),
    m.perm (entry + BitVec.ofNat 64 i) = some Perm.rx ∧
    m.isLazyFree (entry + BitVec.ofNat 64 i) = false ∧
    m.read8 (entry + BitVec.ofNat 64 i) = code[i]

/-- Little-endian image of a binary32 array. -/
def floatBytes (xs : List (BitVec 32)) : List (BitVec 8) := xs.flatMap leBytes32

/-- Entry conditions (ghost value: `(dataP, inP, outP)`), for a frame of `stackNeed` bytes:
`x0 = dataP`, `x3 = n`, `x4 = 1`, `4 ≤ n < 2^61`, no wrap of the input range; `x1`, `x2`
unconstrained. Memory: the pointer array `[outP, inP]` and the input **read-only**, the output word
holding `o` read-write, `stackNeed` bytes below `sp` (any contents). -/
def visPre (stackNeed : ℕ) (xs : List (BitVec 32)) (o : BitVec 32)
    (a : BitVec 64 × BitVec 64 × BitVec 64) (s0 : State) : Specs.Dsl.SepProp :=
  Specs.Dsl.SepProp.sepConj
    (Specs.Dsl.SepProp.pure (s0.readReg64 .x0 = a.1 ∧ s0.readReg64 .x3 = BitVec.ofNat 64 xs.length ∧
      s0.readReg64 .x4 = 1#64 ∧ 4 ≤ xs.length ∧ xs.length < visMaxN ∧
      a.2.1.toNat + 4 * xs.length ≤ 2 ^ 64))
    (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytesRO a.1 (leBytes64 a.2.2 ++ leBytes64 a.2.1))
      (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytesRO a.2.1 (floatBytes xs))
        (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytes a.2.2 (leBytes32 o))
          (Specs.Dsl.stackFrame s0 stackNeed))))

/-- Exit: pointer array and input unchanged, the frame returned (any contents), the output word
holds some `r` with `Q s0 sf r`. -/
def visPost (stackNeed : ℕ) (xs : List (BitVec 32)) (Q : State → State → BitVec 32 → Prop)
    (a : BitVec 64 × BitVec 64 × BitVec 64) (s0 sf : State) : Specs.Dsl.SepProp :=
  Specs.Dsl.SepProp.sepExists fun r : BitVec 32 =>
    Specs.Dsl.SepProp.sepConj (Specs.Dsl.SepProp.pure (Q s0 sf r))
      (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytesRO a.1 (leBytes64 a.2.2 ++ leBytes64 a.2.1))
        (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytesRO a.2.1 (floatBytes xs))
          (Specs.Dsl.SepProp.sepConj (Specs.Dsl.pointsToBytes a.2.2 (leBytes32 r))
            (Specs.Dsl.stackFrame s0 stackNeed))))

/-- The spec with initial `*out = o` and exit predicate `Q`. -/
def visSpec (stackNeed : ℕ) (xs : List (BitVec 32)) (o : BitVec 32)
    (Q : State → State → BitVec 32 → Prop) : Specs.Dsl.Spec (BitVec 64 × BitVec 64 × BitVec 64) where
  pre := visPre stackNeed xs o
  post := visPost stackNeed xs Q

/-- Contract exit predicate: the stored `r` satisfies `SumPost o n x r` (accuracy conditional on
admissibility, special values unconditional) and FPSR only gains justified exception bits. -/
def visContractPost (xs : List (BitVec 32)) (o : BitVec 32) (s0 sf : State) (r : BitVec 32) : Prop :=
  SumPost o xs.length (xsFun xs) r ∧ FpsrPost s0 sf

/-- **Binary contract v2, generic form**, for entry invariant `entryInv` and frame `stackNeed`:
for **every** input (no admissibility hypothesis here: NaN, `±∞` and overflowing inputs included),
every initial `*out = o` and every 4-aligned placement below `2^48`, the trusted judgment
`subroutineOkExt` holds: every execution over the extended ISA terminates (returns) without fault,
preserves `sp` and the AAPCS64 callee-saved registers, keeps the caller's frame `R`, and ends with
`visPost` (pointer array and input unchanged, frame returned, `*out = r` with `visContractPost`). -/
def VisContractWith (entryInv : State → Prop) (stackNeed : ℕ) (code : List (BitVec 8)) : Prop :=
  ∀ (xs : List (BitVec 32)) (o : BitVec 32) (entry : BitVec 64),
    entry.toNat % 4 = 0 → entry.toNat + code.length ≤ 2 ^ 48 →
    FPLean.Trusted.subroutineOkExt (VisCodeAt code entry) entry
      (visSpec stackNeed xs o (visContractPost xs o)) entryInv

/-- Entry invariant of the SVE128 binary: SVE vector length 128 bits (`ZCR_EL1.LEN = 0`), required by
its scalar tail (`whilelo`/`ld1w`/`FADDA` stepping by 4). -/
def VL128 (s0 : State) : Prop := s0.sve.vlLen = 0

/-- **(b) SVE128 binary contract v2** (`code` = the `0x5c4` bytes at `0x33dc3b0`). -/
def VisContractV2_SVE128 (code : List (BitVec 8)) : Prop :=
  VisContractWith VL128 visStackSVE128 code

/-- **(b) DEFAULT binary contract v2** (`code` = the `0x588` bytes at `0x4fc2720`): no VL
requirement (NEON only). -/
def VisContractV2_DEFAULT (code : List (BitVec 8)) : Prop :=
  VisContractWith (fun _ => True) visStackDEFAULT code

end Binary

end FPLean.TorchSum.V2
