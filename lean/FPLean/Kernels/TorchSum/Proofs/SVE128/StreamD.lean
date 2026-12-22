import FPLean.Kernels.TorchSum.Proofs.SVE128.KitMem
import FPLean.Kernels.TorchSum.Proofs.SVE128.KitLoop

/-!
# Phase 2, stream D: `comb2`, `vtLoop`, `vtIdx`, `fold` (fields of `RegionFactsOpen`)
-/

set_option autoImplicit false

namespace FPLean.Kernels.SVE128

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail FPLean.Spikes.Integration AtomSep

/-- `0x3b0`: `mov x0, x12`. -/
theorem vtIdx_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x3b0 vtIdxWords) :
    ∀ E ps f, Region code E false (CutPs E 0x3b0 ps f) (CutFold E ps f) := by
  intro E ps f s _ _ hm hs
  obtain ⟨hpc, hmid, hlen, hv⟩ := hs
  have hc := fetch_of_codeHas hm hcw (by decide)
  have h0 : Tr s s (pcAt (E.pcOf 0x3b0) 0) s.regs.read s.vregs.read 0#32 s.pstate :=
    (tr_init s hmid.run).pc_eq (by rw [hpc]; simp [pcAt])
  bstep h0, hc, 0, (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 12#5) .LSL 0)
  have h1 := tr_movR' h0 0#5 12#5
  have hg : ∀ i : BitVec 5, i ≠ 0#5 → upd s.regs.read 0#5 (s.regs.read 12#5) i = s.regs.read i :=
    fun i h => upd_ne _ _ h
  refine StepReachesExt.here ⟨keep_of_eq h1.mem fun i hi => (h1.regs i).trans (hg i hi), ⟨?_, ?_, hlen, ?_⟩, ?_⟩
  · rw [h1.pc]; unfold pcAt Env.pcOf; bv_omega
  · simpa using mid_of_tr hmid h1 (fun i hi => hg i (by revert i; decide)) fun _ => hg _ (by decide)
  · intro k hk hn; rw [h1.vregs]; exact hv k hk hn
  · rw [h1.regs, upd_eq]; exact hmid.ctl.x12.trans (x12v_eq E)

end FPLean.Kernels.SVE128
