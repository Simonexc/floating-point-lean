import FPLean.Skeleton.Proof
import FPLean.Lemmas.SumTreeWitness

/-!
# Non-vacuity of the walking skeleton (`FPLean.Skeleton.SkeletonSum`)

Input `wxs = [1.0f, 2^-24·(1+2^-23), 2^-24·(1+2^-23)]` (`FPLean.Lemmas.wxs`, `n = 3`):

* it is admissible (`wxs_admissible`), so `skeleton_sum` applies to it (`skeleton_wxs`);
* `n = 3` means the loop at `+0x08` runs three times (`cbz` not taken, `b.ne` taken twice; see
  `FPLean.Spikes.Sum.sum_loop`, whose induction is on the remaining trip count);
* both additions after the exact `+0 + x₀` round (inexact), the returned value `0x3F800002`
  differs from the exact sum, and the error exceeds the bound with exponent `n - 2`, so the
  `γ_{n-1}` factor is needed (`skeleton_nonvacuous`);
* the postcondition pins the result: any `rb'` satisfying it has `s0 = 0x3F800002`
  (`post_pins_result`, from the bit-level T1 post that the real-number post weakens).

Satisfiability of the separation-logic precondition in a concrete machine state is not shown here
(`pre_pure_satisfiable` covers only the register/arithmetic part); it is shown for the
trusted-vocabulary restatement in `Skeleton/AdequacyWitness.lean` (`skeleton_trusted_nonvacuous`),
which is derived from `skeleton_sum`.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Skeleton

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas

theorem sumModel_wxs : sumModel wxs = 0x3F800002#32 := by decide +kernel

theorem wxs_finite : ∀ b ∈ wxs, IsFinite32 b := by
  intro b hb
  simp only [wxs, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> decide

theorem realSum_wxs : realSum wxs = 1 + 2 * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)) := by
  simp only [realSum, wxs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [toReal32_one, toReal32_wb]; ring

theorem absSum_wxs : absSum wxs = 1 + 2 * ((2 ^ 23 + 1) * 2 ^ (-47 : ℤ)) := by
  simp only [absSum, wxs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [toReal32_one, toReal32_wb, abs_one, abs_of_pos (by positivity)]; ring

theorem wxs_admissible : SumAdmissible wxs := by
  have hn : wxs.length = 3 := rfl
  refine ⟨wxs_finite, ?_, ?_⟩
  · rw [hn, absSum_wxs, u32_eq, ovfThreshold32]; norm_num
  · rw [hn, u32_eq]; norm_num

/-- The skeleton theorem instantiated at the witness (any placement, address, permission). -/
theorem skeleton_wxs (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (x : BitVec 64)
    (dq : Dfrac) :
    AbiCallOk onExit (pl.atomAddr sumAtom.id) (CodeAtomLoaded sumAtom pl) (sumRealSpec wxs x dq) :=
  skeleton_sum onExit pl wxs x dq wxs_admissible

/-- Non-vacuity: `n = 3` (three loop iterations), admissible, the returned value is accurate but
inexact, and the bound with exponent `n - 2` would be violated. -/
theorem skeleton_nonvacuous :
    wxs.length = 3 ∧ SumAdmissible wxs ∧ SumAccurate wxs (sumModel wxs) ∧
    sumModel wxs = 0x3F800002#32 ∧
    toReal32 (sumModel wxs) ≠ realSum wxs ∧
    ((1 + u32) ^ (wxs.length - 2) - 1) * absSum wxs < |toReal32 (sumModel wxs) - realSum wxs| := by
  refine ⟨rfl, wxs_admissible, sumModel_accurate wxs wxs_admissible, sumModel_wxs, ?_, ?_⟩
  · rw [sumModel_wxs, toReal32_w2, realSum_wxs]; norm_num
  · have hn : wxs.length = 3 := rfl
    rw [sumModel_wxs, toReal32_w2, realSum_wxs, absSum_wxs, hn, u32_eq]; norm_num [abs_of_pos]

/-- The pure (register/arithmetic) part of `sumRealSpec`'s precondition is satisfiable for the
witness, at a concrete address. -/
theorem pre_pure_satisfiable :
    ∃ (rb : MachineRegs) (x : BitVec 64),
      rb.x0 = x ∧ rb.x1 = BitVec.ofNat 64 wxs.length ∧ x.toNat + 4 * wxs.length ≤ 2 ^ 64 :=
  ⟨{ (default : MachineRegs) with x0 := 0x10000#64, x1 := 3#64 }, 0x10000#64, rfl, rfl, by decide⟩

/-- The T1 post (which `sumRealSpec`'s post weakens) determines `s0` on the witness. -/
theorem post_pins_result (rb' : MachineRegs)
    (h : rb'.simd.v0 = (sumModel wxs).zeroExtend 128) :
    rb'.simd.v0.truncate 32 = 0x3F800002#32 := by
  rw [h, sumModel_wxs]; decide

end FPLean.Skeleton
