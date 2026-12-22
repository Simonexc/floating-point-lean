import FPLean.Kernels.TorchSum.Proofs.SVE128.PinnedCode
import FPLean.Kernels.TorchSum.Proofs.SVE128.Words
import FPLean.Spikes.Integration.Open

/-!
# The pinned bytes hold every code word the region proofs assume (kernel `decide`)
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.Kernels.SVE128

open FPLean.Spikes.Integration FPLean.Spikes.Body FPLean.Spikes.Cascade

theorem pinnedCode_length : pinnedCode.length = 0x5c4 := by decide +kernel

/-- One pass over the bytes: `bs` starts with the little-endian words `ws`. -/
def startsWith : List (BitVec 8) → List (BitVec 32) → Bool
  | _, [] => true
  | b0 :: b1 :: b2 :: b3 :: bs, w :: ws => (b3 ++ b2 ++ b1 ++ b0 : BitVec 32) == w && startsWith bs ws
  | _, _ :: _ => false

theorem startsWith_spec : ∀ (ws : List (BitVec 32)) (bs : List (BitVec 8)), startsWith bs ws = true →
    4 * ws.length ≤ bs.length ∧
      ∀ k, k < ws.length → AsmCore.word32OfBytesLE bs (4 * k) = ws.getD k 0#32
  | [], _, _ => ⟨by simp, fun k hk => absurd hk (by simp)⟩
  | w :: ws, b0 :: b1 :: b2 :: b3 :: bs, h => by
    simp only [startsWith, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := startsWith_spec ws bs h.2
    refine ⟨by simp only [List.length_cons]; omega, fun k hk => ?_⟩
    cases k with
    | zero => rw [← h.1]; simp [AsmCore.word32OfBytesLE]
    | succ k =>
      have := h2 k (by simpa using hk)
      rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega]
      simpa [AsmCore.word32OfBytesLE, Nat.add_right_comm _ 1] using this
  | _ :: _, [], h => by simp [startsWith] at h
  | _ :: _, [_], h => by simp [startsWith] at h
  | _ :: _, [_, _], h => by simp [startsWith] at h
  | _ :: _, [_, _, _], h => by simp [startsWith] at h

theorem codeHasWords_of {code : List (BitVec 8)} {off : Nat} {ws : List (BitVec 32)}
    (ho : off ≤ code.length) (h : startsWith (code.drop off) ws = true) : CodeHasWords code off ws := by
  obtain ⟨h1, h2⟩ := startsWith_spec ws _ h
  rw [List.length_drop] at h1
  refine ⟨by omega, fun k hk => ?_⟩
  rw [← h2 k hk]
  simp only [AsmCore.word32OfBytesLE, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

/-- The nine places the integration skeleton needs. -/
theorem pinned_codeWords : CodeWords pinnedCode where
  entry := codeHasWords_of (by decide +kernel) (by decide +kernel)
  body := codeHasWords_of (by decide +kernel) (by decide +kernel)
  reload := codeHasWords_of (by decide +kernel) (by decide +kernel)
  prom := codeHasWords_of (by decide +kernel) (by decide +kernel)
  zl1 := codeHasWords_of (by decide +kernel) (by decide +kernel)
  count := codeHasWords_of (by decide +kernel) (by decide +kernel)
  noTail := codeHasWords_of (by decide +kernel) (by decide +kernel)
  epi := codeHasWords_of (by decide +kernel) (by decide +kernel)
  comb1 := codeHasWords_of (by decide +kernel) (by decide +kernel)

theorem pinned_pro1 : CodeHasWords pinnedCode 0x000 pro1Words := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_pro2 : CodeHasWords pinnedCode 0x0b0 pro2Words := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_pro3 : CodeHasWords pinnedCode 0x0c8 pro3Words := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_left1 : CodeHasWords pinnedCode 0x290 left1Words := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_left2 : CodeHasWords pinnedCode 0x2a0 left2Words := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_left3 : CodeHasWords pinnedCode 0x2a8 left3Words := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_leftLoop : CodeHasWords pinnedCode 0x2d8 leftLoopWords := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_comb2 : CodeHasWords pinnedCode 0x324 comb2Words := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_vtLoop : CodeHasWords pinnedCode 0x398 vtLoopWords := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_vtIdx : CodeHasWords pinnedCode 0x3b0 vtIdxWords := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_fold : CodeHasWords pinnedCode 0x3b4 foldWords := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_sveTail : CodeHasWords pinnedCode 0x3d8 sveTailWords := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_store : CodeHasWords pinnedCode 0x40c storeWords := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_sideSmallN : CodeHasWords pinnedCode 0x4a8 sideSmallNWords := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_sideLp : CodeHasWords pinnedCode 0x510 sideLpWords := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_sideNoVt : CodeHasWords pinnedCode 0x52c sideNoVtWords := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_sideNoLeft : CodeHasWords pinnedCode 0x534 sideNoLeftWords := codeHasWords_of (by decide +kernel) (by decide +kernel)
theorem pinned_sideNoBlk : CodeHasWords pinnedCode 0x558 sideNoBlkWords := codeHasWords_of (by decide +kernel) (by decide +kernel)

end FPLean.Kernels.SVE128
