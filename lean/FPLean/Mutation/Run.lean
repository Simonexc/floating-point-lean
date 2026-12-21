import FPLean.Mutation.Atoms
import FPLean.Spikes.Sum.Proof
import FPLean.Skeleton.Proof

/-!
# Binary mutants of `kernels/spike_sum/sum.o`: concrete runs in Lean (Phase 1, item 6)

For each binary mutant (`tests/mutation/m{1,2,3,4}_*.s`) and a concrete input `xs`, a
kernel-checked `AbiCallOk` theorem "on `xs`, the mutant returns `s0 = r_mut`", proved by ProofLib
symbolic execution of the mutated instruction bytes (the loop is unrolled on the concrete trip
count; FP results are evaluated by the trusted `fpAdd`/`fpSub` model), and the matching statement
for the original binary, derived from `sum_T1` (`orig_run`). `r_mut ≠ sumModel xs`
(`*_differs`), so the mutant cannot satisfy `SumT1`'s post on any entry state satisfying the
precondition.

These ProofLib-level runs do not by themselves refute `AbiCallOk … mAtom … (sumSpec xs x dq)`.
That needs a concrete state satisfying the precondition. The refutations are done in trusted
vocabulary in `Mutation/Trusted.lean` (`m1_kill` … `m4_kill`).

For m1, m2, m4 the mutant result also violates the *real-number* skeleton post
(`*_not_accurate`: `¬ SumAccurate xs r_mut` on an admissible `xs`). m3 (operand swap) agrees with
the original on every pair of non-NaN operands (IEEE addition is commutative under RNE), so it is
only distinguished by NaN payload propagation, which only the bit-exact T1 post sees.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

namespace FPLean.Mutation

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink FPLean.Spikes.Sum
open FPLean.Bridge FPLean.Lemmas FPLean.Skeleton

/-- Contract "on input `xs`, `s0 = r`" (precondition identical to `sumSpec`). -/
def runSpec (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac) (r : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = x ∧ rb.x1 = BitVec.ofNat 64 xs.length ∧ x.toNat + 4 * xs.length ≤ 2 ^ 64⌝ ∗
      ptsTo x dq (floatBytes xs)
  post := fun _ rb' => ⌜rb'.simd.v0.truncate 32 = r⌝ ∗ ptsTo x dq (floatBytes xs)

/-- `[1.0, 2.0, 3.0]`. -/
def ce123 : List (BitVec 32) := [0x3F800000#32, 0x40000000#32, 0x40400000#32]

/-- `[qNaN(payload 1), qNaN(payload 2)]`. -/
def ceNaN : List (BitVec 32) := [0x7FC00001#32, 0x7FC00002#32]

/-- The original binary on any input: `s0 = sumModel xs` (a corollary of `sum_T1`). -/
theorem orig_run (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (xs : List (BitVec 32))
    (x : BitVec 64) (dq : Dfrac) :
    AbiCallOk onExit (pl.atomAddr sumAtom.id) (CodeAtomLoaded sumAtom pl)
      (runSpec xs x dq (sumModel xs)) := by
  refine AbiCallOk.conseq (spec := sumSpec xs x dq) (Nat.le_refl _) (fun _ => Entails.refl _)
    ?_ (sum_T1 onExit pl xs x dq)
  intro rb rb'
  exact pure_sepConj_elim_left fun ⟨hv, _⟩ =>
    pure_sepConj_intro_left (by rw [hv]; simp) Entails.rfl

theorem sumModel_ce123 : sumModel ce123 = 0x40C00000#32 := by decide +kernel

theorem sumModel_ceNaN : sumModel ceNaN = 0x7FC00001#32 := by decide +kernel

/-- m1 (`fsub`) on `[1, 2, 3]` returns `-6.0`. -/
theorem m1_run (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (x : BitVec 64) (dq : Dfrac) :
    AbiCallOk onExit (pl.atomAddr m1Atom.id) (CodeAtomLoaded m1Atom pl)
      (runSpec ce123 x dq 0xC0C00000#32) := by
  sym_open_inv as ⟨hx0, hx1, hbnd⟩
  have hb : 12 ≤ (floatBytes ce123).length := by decide
  rw [show ce123.length = 3 from rfl] at hx1 hbnd
  sym_steps
  rw [hx0, hx1]
  sym_steps!
  sym_ret

/-- m2 (`n - 1` iterations) on `[1, 2, 3]` returns `3.0`. -/
theorem m2_run (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (x : BitVec 64) (dq : Dfrac) :
    AbiCallOk onExit (pl.atomAddr m2Atom.id) (CodeAtomLoaded m2Atom pl)
      (runSpec ce123 x dq 0x40400000#32) := by
  sym_open_inv as ⟨hx0, hx1, hbnd⟩
  have hb : 12 ≤ (floatBytes ce123).length := by decide
  rw [show ce123.length = 3 from rfl] at hx1 hbnd
  sym_steps
  rw [hx0, hx1]
  sym_steps!
  sym_ret

/-- m3 (`fadd s0, s1, s0`) on `[qNaN₁, qNaN₂]` returns `qNaN₂` (the original returns `qNaN₁`). -/
theorem m3_run (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (x : BitVec 64) (dq : Dfrac) :
    AbiCallOk onExit (pl.atomAddr m3Atom.id) (CodeAtomLoaded m3Atom pl)
      (runSpec ceNaN x dq 0x7FC00002#32) := by
  sym_open_inv as ⟨hx0, hx1, hbnd⟩
  have hb : 8 ≤ (floatBytes ceNaN).length := by decide
  rw [show ceNaN.length = 2 from rfl] at hx1 hbnd
  sym_steps
  rw [hx0, hx1]
  sym_steps!
  sym_ret

/-- m4 (`fadd s1, s0, s1`) on `[1, 2, 3]` returns `+0.0`. -/
theorem m4_run (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (x : BitVec 64) (dq : Dfrac) :
    AbiCallOk onExit (pl.atomAddr m4Atom.id) (CodeAtomLoaded m4Atom pl)
      (runSpec ce123 x dq 0x00000000#32) := by
  sym_open_inv as ⟨hx0, hx1, hbnd⟩
  have hb : 12 ≤ (floatBytes ce123).length := by decide
  rw [show ce123.length = 3 from rfl] at hx1 hbnd
  sym_steps
  rw [hx0, hx1]
  sym_steps!
  sym_ret

theorem m1_differs : (0xC0C00000#32 : BitVec 32) ≠ sumModel ce123 := by
  rw [sumModel_ce123]; decide
theorem m2_differs : (0x40400000#32 : BitVec 32) ≠ sumModel ce123 := by
  rw [sumModel_ce123]; decide
theorem m3_differs : (0x7FC00002#32 : BitVec 32) ≠ sumModel ceNaN := by
  rw [sumModel_ceNaN]; decide
theorem m4_differs : (0x00000000#32 : BitVec 32) ≠ sumModel ce123 := by
  rw [sumModel_ce123]; decide

/-! ## m1, m2, m4 also violate the real-number skeleton post -/

theorem toReal32_1 : toReal32 0x3F800000#32 = 1 := toReal32_one

theorem toReal32_2 : toReal32 0x40000000#32 = 2 := by
  have h1 : sign32 0x40000000#32 = false := by decide
  have h2 : exp32 0x40000000#32 = 128 := by decide
  have h3 : frac32 0x40000000#32 = 0 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

theorem toReal32_3 : toReal32 0x40400000#32 = 3 := by
  have h1 : sign32 0x40400000#32 = false := by decide
  have h2 : exp32 0x40400000#32 = 128 := by decide
  have h3 : frac32 0x40400000#32 = 2 ^ 22 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

theorem toReal32_m6 : toReal32 0xC0C00000#32 = -6 := by
  have h1 : sign32 0xC0C00000#32 = true := by decide
  have h2 : exp32 0xC0C00000#32 = 129 := by decide
  have h3 : frac32 0xC0C00000#32 = 2 ^ 22 := by decide
  unfold toReal32; rw [h1, h2, h3]; norm_num

theorem toReal32_0 : toReal32 0x00000000#32 = 0 := by
  have h2 : exp32 0x00000000#32 = 0 := by decide
  have h3 : frac32 0x00000000#32 = 0 := by decide
  unfold toReal32; rw [h2, h3]; simp

theorem realSum_ce123 : realSum ce123 = 6 := by
  simp only [realSum, ce123, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [toReal32_1, toReal32_2, toReal32_3]; norm_num

theorem absSum_ce123 : absSum ce123 = 6 := by
  simp only [absSum, ce123, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [toReal32_1, toReal32_2, toReal32_3]; norm_num

theorem ce123_admissible : SumAdmissible ce123 := by
  have hn : ce123.length = 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    simp only [ce123, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  · rw [hn, absSum_ce123, u32_eq, ovfThreshold32]; norm_num
  · rw [hn, u32_eq]; norm_num

theorem gamma32_two : gamma32 2 = 2 * 2 ^ (-24 : ℤ) / (1 - 2 * 2 ^ (-24 : ℤ)) := by
  simp [gamma32, u32_eq]

/-- The original binary's result on `ce123` is accurate (instance of the skeleton). -/
theorem orig_accurate_ce123 : SumAccurate ce123 (sumModel ce123) :=
  sumModel_accurate ce123 ce123_admissible

theorem m1_not_accurate : ¬ SumAccurate ce123 0xC0C00000#32 := by
  rintro ⟨_, h⟩
  rw [toReal32_m6, realSum_ce123, absSum_ce123, show ce123.length - 1 = 2 from rfl,
    gamma32_two] at h
  norm_num at h

theorem m2_not_accurate : ¬ SumAccurate ce123 0x40400000#32 := by
  rintro ⟨_, h⟩
  rw [toReal32_3, realSum_ce123, absSum_ce123, show ce123.length - 1 = 2 from rfl,
    gamma32_two] at h
  norm_num at h

theorem m4_not_accurate : ¬ SumAccurate ce123 0x00000000#32 := by
  rintro ⟨_, h⟩
  rw [toReal32_0, realSum_ce123, absSum_ce123, show ce123.length - 1 = 2 from rfl,
    gamma32_two] at h
  norm_num at h

end FPLean.Mutation
