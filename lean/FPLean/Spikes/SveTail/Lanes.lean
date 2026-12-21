import FPLean.Trusted.Proofs.ISAExt
import FPLean.Spikes.SveTail.Spec

/-!
# Lane-level lemmas for the SVE128 tail block (untrusted, proved)

* `getZElem_setZLane64`, `getZElem_readZReg_writeZReg`: `.S` element access through the vendor's
  `Z`-register lane writes and the `VL`-masked `Z` read/write (`VL = 128`).
* `ld1w_go`: the vendor's predicated contiguous-load loop (`Sve.execLd1Normal.go`) for
  `LD1W {Zt.S}, Pg/Z, [..]`: it succeeds when every *active* lane is readable, loads exactly the
  active lanes, and leaves the others as they were (zero, for the `/Z` form).
* `foldFlags`: the `FADDA` accumulator/flags fold splits over list append.
-/

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSimpArgs false

namespace FPLean.Spikes.SveTail

open AsmCore Arm64 FPLean.Trusted

variable {OsExt VmExt : Type}

set_option simprocs false in
theorem getZElem_setZLane64 (z : BitVec 2048) (e e' : Nat) (v : BitVec 64) (he : e < 64)
    (he' : e' < 64) :
    Sve.getZElem (Sve.setZLane64 z e 32 v) e' 32 =
      if e = e' then v.truncate 32 else Sve.getZElem z e' 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold Sve.getZElem Sve.setZLane64
  split
  · subst e'
    have h1 : e * 32 + j < 2048 := by omega
    have h2 : ¬ e * 32 + j < e * 32 := by omega
    have h3 : 32 + j < 64 := by omega
    have h4 : j < 2048 := by omega
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_allOnes, h1, h2, h3, h4, hj]
  · next hne =>
    have h1 : e' * 32 + j < 2048 := by omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h2 : ¬ e' * 32 + j < e * 32 := by omega
      have h3 : ¬ 32 + (e' * 32 + j - e * 32) < 64 := by omega
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
        BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_allOnes, h1, h2, h3, hj]
    · have h2 : e' * 32 + j < e * 32 := by omega
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
        BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_allOnes, h1, h2, hj]

theorem getZElem_zero (e : Nat) : Sve.getZElem 0#2048 e 32 = 0#32 := by
  unfold Sve.getZElem; simp

set_option simprocs false in
/-- With `VL = 128`, an `.S` element `e < 4` of `Z[i]` reads back what `writeZReg` wrote. -/
theorem getZElem_readZReg_writeZReg (t : CpuState OsExt VmExt) (i : BitVec 5) (z : BitVec 2048)
    (hvl : t.sve.vlLen = 0#4) (e : Nat) (he : e < 4) :
    Sve.getZElem ((t.writeZReg i z).readZReg i) e 32 = Sve.getZElem z e 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [CpuState.writeZReg, CpuState.readZReg, VRegFile.read, VRegFile.write, SveState.zMask,
    SveState.vlBits, SveState.vlQuads, hvl, Sve.getZElem]
  have h1 : e * 32 + j < 128 := by omega
  have h2 : e * 32 + j < 2048 := by omega
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, h1, h2, hj]
  intro _
  omega

theorem addr_succ (addr : BitVec 64) (e : Nat) :
    addr + BitVec.ofNat 64 (4 * e) + BitVec.ofNat 64 4 = addr + BitVec.ofNat 64 (4 * (e + 1)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2

/-- The `LD1W` lane loop (`.S`, unsigned, step 4) from lane `e`, `rem` lanes left. -/
theorem ld1w_go [VmMeta VmExt] (s : CpuState OsExt VmExt) (P : BitVec 256) (addr : BitVec 64) :
    ∀ rem e (acc : BitVec 2048), e + rem ≤ 64 →
    (∀ e', e ≤ e' → e' < e + rem → Sve.activePredElem P e' 4 = true →
      s.mem.canRead (addr + BitVec.ofNat 64 (4 * e')) 4 = true) →
    ∃ acc', Sve.execLd1Normal.go .S32 .S32 false s P (BitVec.ofNat 64 4) rem e
        (addr + BitVec.ofNat 64 (4 * e)) acc = some acc' ∧
      ∀ e', e' < 64 → Sve.getZElem acc' e' 32 =
        if e ≤ e' ∧ e' < e + rem ∧ Sve.activePredElem P e' 4 = true then
          s.mem.read32 (addr + BitVec.ofNat 64 (4 * e'))
        else Sve.getZElem acc e' 32 := by
  intro rem
  induction rem with
  | zero =>
    intro e acc _ _
    refine ⟨acc, rfl, fun e' _ => ?_⟩
    rw [ite_eq_right (by omega)]
  | succ k ih =>
    intro e acc hle hcan
    unfold Sve.execLd1Normal.go
    by_cases ha : Sve.activePredElem P e 4 = true
    · have hc := hcan e (Nat.le_refl _) (by omega) ha
      have hb : SveElemSize.bytes SveElemSize.S32 = 4 := rfl
      have hbits : SveElemSize.bits SveElemSize.S32 = 32 := rfl
      simp only [hb, hbits, ha, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, addr_succ]
      obtain ⟨acc', hgo, hget⟩ := ih (e + 1) _ (by omega)
        (fun e' h1 h2 h3 => hcan e' (by omega) (by omega) h3)
      refine ⟨acc', hgo, fun e' he' => ?_⟩
      rw [hget e' he']
      by_cases hee : e = e'
      · subst hee
        rw [ite_eq_right (by omega), getZElem_setZLane64 _ _ _ _ (by omega) he', ite_eq_left rfl,
          ite_eq_left ⟨Nat.le_refl _, by omega, ha⟩]
        simp [Sve.readMemElem, BitVec.truncate, BitVec.setWidth_setWidth_of_le]
      · rw [getZElem_setZLane64 _ _ _ _ (by omega) he', ite_eq_right hee]
        by_cases hc' : e + 1 ≤ e' ∧ e' < e + 1 + k ∧ Sve.activePredElem P e' 4 = true
        · rw [ite_eq_left hc', ite_eq_left ⟨by omega, by omega, hc'.2.2⟩]
        · rw [ite_eq_right hc', ite_eq_right (fun h => hc' ⟨by omega, by omega, h.2.2⟩)]
    · have hb : SveElemSize.bytes SveElemSize.S32 = 4 := rfl
      simp only [hb, ha, Bool.false_eq_true, ↓reduceIte, addr_succ]
      obtain ⟨acc', hgo, hget⟩ := ih (e + 1) acc (by omega)
        (fun e' h1 h2 h3 => hcan e' (by omega) (by omega) h3)
      refine ⟨acc', hgo, fun e' he' => ?_⟩
      rw [hget e' he']
      by_cases hc' : e + 1 ≤ e' ∧ e' < e + 1 + k ∧ Sve.activePredElem P e' 4 = true
      · rw [ite_eq_left hc', ite_eq_left ⟨by omega, by omega, hc'.2.2⟩]
      · rw [ite_eq_right hc']
        by_cases hee : e = e'
        · subst hee; rw [ite_eq_right (fun h => ha h.2.2)]
        · rw [ite_eq_right (fun h => hc' ⟨by omega, by omega, h.2.2⟩)]

/-- The flags component of a fold is the initial flags OR the flags of the fold from `0`. -/
theorem foldFlags (xs : List (BitVec 32)) (a f : BitVec 32) :
    xs.foldl addStep (a, f) = ((xs.foldl addStep (a, 0#32)).1, f ||| (xs.foldl addStep (a, 0#32)).2) := by
  induction xs generalizing a f with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, addStep]
    rw [ih, ih (fpAdd32F a x).1 (0#32 ||| (fpAdd32F a x).2)]
    simp [BitVec.or_assoc]

end FPLean.Spikes.SveTail
