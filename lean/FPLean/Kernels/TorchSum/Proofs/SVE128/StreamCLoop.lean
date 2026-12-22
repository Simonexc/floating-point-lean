import FPLean.Kernels.TorchSum.Proofs.SVE128.KitMem
import FPLean.Kernels.TorchSum.Proofs.SVE128.KitLoop

/-!
# Phase 2, stream C: `leftLoop` (field of `RegionFactsOpen`), from `KitLoop.loopG`
-/

set_option autoImplicit false

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

/-- Registers of the leftover loop: accumulators `lfReg 0 … 7`, then the scratch registers. -/
def llReg (k : Nat) : BitVec 5 :=
  [0#5, 1#5, 4#5, 2#5, 5#5, 6#5, 7#5, 3#5, 11#5, 21#5, 28#5, 22#5].getD k 0#5

theorem llReg_acc : ∀ k, k < 8 → llReg k = lfReg k := by decide

theorem llReg_inj : ∀ i j, i < 12 → j < 12 → (llReg i = llReg j ↔ i = j) := by
  have h : ∀ i, i < 12 → ∀ j, j < 12 → (llReg i = llReg j ↔ i = j) := by decide
  exact fun i j hi hj => h i hi j hj

theorem leftLoop_words : LoopWords leftLoopWords llReg 8#5 where
  d0 := rfl
  x0 := by decide
  d1 := rfl
  x1 := by decide
  d2 := rfl
  x2 := by decide
  f3 := by decide
  d4 := rfl
  x4 := by decide
  f5 := by decide
  d6 := rfl
  x6 := by decide
  f7 := by decide
  d8 := rfl
  x8 := by decide
  f9 := by decide
  f10 := by decide
  f11 := by decide
  d12 := rfl
  x12 := by decide
  f13 := by decide
  f14 := by decide
  d15 := rfl
  x15 := by decide
  d16 := rfl
  x16 := by decide

/-- Rows `r … r + c - 1` of the input, as the loop reads them (the adapter of `body_field`). -/
theorem rows_of_memOK {code : List (BitVec 8)} {E : Env} {m : Memory} (hm : MemOK code E m) (r c : Nat)
    (hr : r + c ≤ E.m) : ∀ j k, j < c → k < 8 →
      m.canRead (E.inP + BitVec.ofNat 64 (128 * r) + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k)) 16 = true ∧
      m.read128 (E.inP + BitVec.ofNat 64 (128 * r) + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k)) =
        rowV E.x (r + j) k := by
  have hn : 32 * (r + c) ≤ E.xs.length := by
    have := Nat.div_mul_le_self E.n 32
    simp only [Env.n, Env.m] at *
    omega
  refine rowData_of_bytes (m := m) (x := E.inP) r c hn ?_
  intro i hi
  have hl : (FPLean.Spikes.Sum.floatBytes E.xs).length = 4 * E.n :=
    FPLean.Spikes.Sum.floatBytes_length E.xs
  obtain ⟨p, mr, v⟩ := hm.input i (by omega)
  refine ⟨p, isLazyFree_of_meta mr, ?_⟩
  rw [v]
  have hi' : i < (List.flatMap leBytes32 E.xs).length := hi
  simp only [V2.floatBytes, FPLean.Spikes.Sum.floatBytes, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some]

/-- `0x2d8–0x318`: the leftover loop, rows `r0 … m-1`. -/
theorem leftLoop_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x2d8 leftLoopWords) :
    ∀ E r0 a f, Region code E false (CutLeftLoop E r0 a f)
      (CutComb1 E r0 a (f ||| loopFlags E.x (zeros 32) r0 (E.m - r0))) := by
  intro E r0 a f s hv _ hm hs
  obtain ⟨⟨hpc, hmid, hlv, hle, hl1, hl2, hl3⟩, hlt, hx0, hsp, hl0⟩ := hs
  have hm56 := m_lt E hv
  have hend : s.regs.read 8#5 =
      E.inP + BitVec.ofNat 64 (128 * r0) + BitVec.ofNat 64 (128 * (E.m - r0)) := by
    rw [hmid.ctl.x8, BitVec.add_assoc, ofNat_add]; congr 2; omega
  have hloop := loopG leftLoop_words (by decide) (by decide) llReg_inj (E.pcOf 0x2d8) E.x (E.m - r0) s _
    (zeros 32) r0 (by omega) (by omega) (by simp [zeros]) hmid.run hpc
    (fun k hk => fetch_of_codeHas hm hcw (by decide) k hk) hx0 hend
    (fun k hk => by rw [llReg_acc k hk]; exact hl0 k hk) (rows_of_memOK hm r0 (E.m - r0) (by omega))
  refine StepReachesExt.trans hloop fun t ht => StepReachesExt.here ⟨keep_of_eq ht.mem ht.regs, ?_⟩
  have hvr : ∀ i : BitVec 5, (∀ k, k < 12 → i ≠ llReg k) → t.vregs.read i = s.vregs.read i := ht.vregs
  refine ⟨?_, ⟨ht.run, ht.sp.trans hmid.sp, ht.vl.trans hmid.vl, ?_,
    ctl_congr hmid.ctl fun i hi => ht.regs i (by revert i; decide), slots_congr ht.mem hmid.slots,
    fun h => (ht.regs _ (by decide)).trans (hmid.x21 h)⟩, hlv, hlt, ht.mem ▸ hsp, ?_, ?_, ?_, ?_⟩
  · rw [ht.pc]; unfold pcAt Env.pcOf; bv_omega
  · rw [ht.fpsr, hmid.fpsr, BitVec.or_assoc]
  · intro k hk; rw [← llReg_acc k hk]; exact ht.accs k hk
  · intro k hk _
    rw [hvr _ (by revert k; decide), hl1 k hk (by simp)]
  · intro k hk hsk
    rw [hvr _ (by revert k hsk; decide), hl2 k hk (by simp)]
  · intro k hk hsk
    rw [hvr _ (by revert k hsk; decide), hl3 k hk (by simp)]

end FPLean.Kernels.SVE128
