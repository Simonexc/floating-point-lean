import FPLean.Spikes.Sum.Lemmas

/-! Proof of `SumT1` (statement in `FPLean.Spikes.Sum.Spec`) for `kernels/spike_sum/sum.o`. -/

set_option autoImplicit false
set_option Elab.async false

namespace FPLean.Spikes.Sum

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- Loop invariant at the loop head `+0x08`, by induction on the number `k + 1` of remaining
elements: `i` elements consumed, `x0 = x + 4i`, `x1 = k + 1`, `s0 = sumModel (xs.take i)`,
`FPSR = fpsr₀ ||| sumFlags (xs.take i)`; all other registers are those of the entry state `rb0`
(`v1` and `pstate` arbitrary). -/
theorem sum_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (xs : List (BitVec 32))
    (x : BitVec 64) (dq : Dfrac) (rb0 : MachineRegs) (hbnd : x.toNat + 4 * xs.length ≤ 2 ^ 64) :
    ∀ (k i : Nat) (a0 a1 : BitVec 64) (p : PState) (f : BitVec 32) (s t : BitVec 128),
      i + (k + 1) = xs.length →
      a0 = x + BitVec.ofNat 64 (4 * i) → a1 = BitVec.ofNat 64 (k + 1) →
      s = (sumModel (xs.take i)).zeroExtend 128 → f = rb0.fpsr ||| sumFlags (xs.take i) →
      Reaches onExit (pl.atomAddr sumAtom.id + 8#64)
        (CodeAtomLoaded sumAtom pl ∗
          regsOwn { rb0 with x0 := a0, x1 := a1, pstate := p, fpsr := f,
                             simd := { rb0.simd with v0 := s, v1 := t } } ∗
          ptsTo x dq (floatBytes xs) ∗ StackBelow rb0.sp 0)
        (sumPost xs x dq rb0) := by
  intro k
  induction k with
  | zero =>
    intro i a0 a1 p f s t hlen ha0 ha1 hs hf
    subst ha0 ha1 hs hf
    have hb : 4 * i + 4 ≤ (floatBytes xs).length := by rw [floatBytes_length]; omega
    sym_steps!
    sym_ret
    have hi : i < xs.length := by omega
    have htake : xs.take (i + 1) = xs := List.take_of_length_le (by omega)
    rw [readSlice_floatBytes xs i hi]
    refine ⟨?_, ?_⟩
    · have e := sumModel_take_succ xs i hi
      rw [htake] at e
      rw [e]; rfl
    · have e := sumFlags_take_succ xs i hi
      rw [htake] at e
      rw [e, BitVec.or_assoc]; rfl
  | succ k ih =>
    intro i a0 a1 p f s t hlen ha0 ha1 hs hf
    subst ha0 ha1 hs hf
    have hb : 4 * i + 4 ≤ (floatBytes xs).length := by rw [floatBytes_length]; omega
    sym_steps!
    have hi : i < xs.length := by omega
    rw [readSlice_floatBytes xs i hi]
    sym_branch hbr
    · refine ih (i + 1) _ _ _ _ _ _ (by omega) ?_ ?_ ?_ ?_
      · rw [show 4 * (i + 1) = 4 * i + 4 by omega]
      · bv_omega
      · rw [sumModel_take_succ xs i hi]; rfl
      · rw [sumFlags_take_succ xs i hi, BitVec.or_assoc]; rfl
    · exfalso
      have hk : k + 1 + 1 < 2 ^ 64 := by rw [floatBytes_length] at hb; omega
      have h1 : BitVec.ofNat 64 (k + 1 + 1) = 1#64 := by simpa using hbr
      have h2 := congrArg BitVec.toNat h1
      simp [Nat.mod_eq_of_lt hk] at h2

theorem sum_T1 : SumT1 := by
  intro onExit pl xs x dq
  sym_open_inv as ⟨hx0, hx1, hbnd⟩
  have hn : xs.length < 2 ^ 64 := by omega
  sym_steps
  sym_branch hbr
  · rw [hx1] at hbr
    have h1 : BitVec.ofNat 64 xs.length = 0#64 := by simpa using hbr
    have h2 := congrArg BitVec.toNat h1
    simp [Nat.mod_eq_of_lt hn] at h2
    subst h2
    sym_ret
    exact ⟨rfl, by simp [sumFlags]⟩
  · rw [hx0, hx1]
    rw [hx1] at hbr
    obtain ⟨k, hk⟩ : ∃ k, xs.length = k + 1 := by
      cases h : xs.length with
      | zero => simp [h] at hbr
      | succ k => exact ⟨k, rfl⟩
    refine Reaches.mono_pre (by sep_perm)
      (sum_loop onExit pl xs x dq rb0 hbnd k 0 x (BitVec.ofNat 64 xs.length) rb0.pstate rb0.fpsr 0#128
        rb0.simd.v1 (by omega) ?_ ?_ ?_ ?_)
    · simp
    · rw [hk]
    · rfl
    · simp [sumFlags]

end FPLean.Spikes.Sum
