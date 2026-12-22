-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Cascade.Runs

/-!
# Spike B: proof of `PromoteStep` (untrusted, proved)

The three paths of the promotion block, executed over `StepExt` with `Body.Tr`:
the three level folds are the generic `foldRun` (24 vector `FADD .4S`, trusted extension), the
re-zeroing is the generic `movRun`; the two `tst`/`b.ne` pairs, the two `movi` and the `b` are
single steps. Register lookups at the exit go through `regsAfter_hit` / `regsAfter_miss` with
side conditions decided on the concrete register maps; the branch conditions become the model's
`Nat` conditions by `and_bne_iff`; `promote` and `promFlags` are unfolded per path.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

namespace FPLean.Spikes.Cascade

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.SveTail FPLean.Spikes.Body

variable {OsExt VmExt : Type}

/-! ## Code -/

/-- Word at offset `4 n` from `base` (the two regions of `PromCode`). -/
def promW (n : Nat) : BitVec 32 :=
  if n < 173 then promWords.getD n 0#32 else zl1Words.getD (n - 173) 0#32

theorem fetchW {m : Mem VmExt} {base : BitVec 64} (hc : PromCode m base) (k : Nat)
    (hk : k < 44 ∨ (173 ≤ k ∧ k < 182)) : fetchWord m (pcAt base k) = some (promW k) := by
  rcases hk with hk | ⟨h1, h2⟩
  · have h' : k < 173 := by omega
    rw [hc.1 k hk, promW]
    simp only [h', ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k < promWords.length by rw [promWords_length]; exact hk),
      Option.getD_some]
  · have := hc.2 (k - 173) (by omega)
    have h' : ¬ k < 173 := by omega
    rw [show 173 + (k - 173) = k by omega] at this
    rw [this, promW]
    simp only [h', ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k - 173 < zl1Words.length by rw [zl1Words_length]; omega),
      Option.getD_some]

theorem fetchT {s0 t : CpuState OsExt VmExt} {base : BitVec 64} {gr : BitVec 5 → BitVec 64}
    {vr : BitVec 5 → BitVec 128} {fl : BitVec 32} {ps : PState} {k : Nat}
    (h : Tr s0 t (pcAt base k) gr vr fl ps) (hc : PromCode s0.mem base)
    (hk : k < 44 ∨ (173 ≤ k ∧ k < 182)) : fetchWord t.mem t.pc = some (promW k) := by
  rw [h.mem, h.pc]; exact fetchW hc k hk

/-- Register `k` of the 15 re-zeroing moves at `0x5f4` and of the 7 at `0x838`. -/
def zReg (k : Nat) : BitVec 5 :=
  [23#5, 22#5, 24#5, 11#5, 21#5, 20#5, 25#5, 12#5, 19#5, 18#5, 17#5, 16#5, 15#5, 14#5, 13#5].getD k 0#5
def zReg' (k : Nat) : BitVec 5 := [19#5, 18#5, 17#5, 16#5, 15#5, 14#5, 13#5].getD k 0#5

theorem dec8 : ∀ i, i < 8 →
    decodeExt (promW (0 + i)) = some (.faddV4S (accReg ([0, 1, 2, 3, 4, 5, 6, 7].getD i 0))
      (l1Reg ([0, 1, 2, 3, 4, 5, 6, 7].getD i 0)) (l1Reg ([0, 1, 2, 3, 4, 5, 6, 7].getD i 0))) := by
  decide
theorem dec18 : ∀ i, i < 8 →
    decodeExt (promW (10 + i)) = some (.faddV4S (l1Reg ([0, 1, 2, 3, 4, 5, 6, 7].getD i 0))
      (l2Reg ([0, 1, 2, 3, 4, 5, 6, 7].getD i 0)) (l2Reg ([0, 1, 2, 3, 4, 5, 6, 7].getD i 0))) := by
  decide
theorem dec20 : ∀ i, i < 1 →
    decodeExt (promW (20 + i)) = some (.faddV4S (l2Reg ([7].getD i 0))
      (l3Reg ([7].getD i 0)) (l3Reg ([7].getD i 0))) := by
  decide
theorem dec22 : ∀ i, i < 7 →
    decodeExt (promW (22 + i)) = some (.faddV4S (l2Reg ([0, 1, 2, 3, 4, 5, 6].getD i 0))
      (l3Reg ([0, 1, 2, 3, 4, 5, 6].getD i 0)) (l3Reg ([0, 1, 2, 3, 4, 5, 6].getD i 0))) := by
  decide
theorem dec29 : ∀ i, i < 15 →
    decode (promW (29 + i)) =
        some (iMovV 8#5 (zReg ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].getD i 0))) ∧
      decodeExt (promW (29 + i)) = none := by
  decide
theorem dec174 : ∀ i, i < 7 →
    decode (promW (174 + i)) = some (iMovV 12#5 (zReg' ([0, 1, 2, 3, 4, 5, 6].getD i 0))) ∧
      decodeExt (promW (174 + i)) = none := by
  decide

theorem d8 : decode (promW 8) = some (iTst 20#5 6#5) := by decide
theorem d8x : decodeExt (promW 8) = none := by decide
theorem d9 : decode (promW 9) = some (.bCond .NE 0x8c#64) := by decide
theorem d9x : decodeExt (promW 9) = none := by decide
theorem d18 : decode (promW 18) = some (iTst 11#5 6#5) := by decide
theorem d18x : decodeExt (promW 18) = none := by decide
theorem d19 : decode (promW 19) = some (.bCond .NE 0x268#64) := by decide
theorem d19x : decodeExt (promW 19) = none := by decide
theorem d21 : decode (promW 21) = some (iMovi0 8#5) := by decide
theorem d21x : decodeExt (promW 21) = none := by decide
theorem d173 : decode (promW 173) = some (iMovi0 12#5) := by decide
theorem d173x : decodeExt (promW 173) = none := by decide
theorem d181 : decode (promW 181) = some (.b 0xfffffffffffffddc#64) := by decide
theorem d181x : decodeExt (promW 181) = none := by decide

end FPLean.Spikes.Cascade
