import FPLean.Kernels.TorchSum.Proofs.SVE128.Pinned
import FPLean.Kernels.TorchSum.Proofs.SVE128.StreamA
import FPLean.Kernels.TorchSum.Proofs.SVE128.StreamAPro1
import FPLean.Kernels.TorchSum.Proofs.SVE128.StreamB
import FPLean.Kernels.TorchSum.Proofs.SVE128.StreamC
import FPLean.Kernels.TorchSum.Proofs.SVE128.StreamCLoop
import FPLean.Kernels.TorchSum.Proofs.SVE128.StreamD
import FPLean.Kernels.TorchSum.Proofs.SVE128.StreamDComb
import FPLean.Kernels.TorchSum.Proofs.SVE128.StreamDVt
import FPLean.Kernels.TorchSum.Proofs.SVE128.StreamDFold
import FPLean.Kernels.TorchSum.Proofs.SVE128.StreamETail
import FPLean.Kernels.TorchSum.Proofs.SVE128.StreamEStore
import FPLean.Kernels.TorchSum.Proofs.SVE128.EntryWitness
import FPLean.Kernels.TorchSum.Proofs.SVE128.EntryWitnessAll
import FPLean.Kernels.TorchSum.Proofs.ContractV2_2

/-!
# The flagship theorem: `VisT1V2_SVE128 pinnedCode`, unconditional

* `regionFactsOpen_pinned`: the 18 open fields of the integration skeleton, for `pinnedCode`.
* `visT1V2_SVE128_pinned`: the approved T1 statement for the pinned wheel's bytes, no hypotheses.
* `visContractV2_2_SVE128_pinned`: the binary contract v2.2 for the same bytes, no hypotheses. Its
  **statement** is still PROPOSED (not approved), although it is proved.
* `pinned_run`: the theorem applied to the concrete entry state of `EntryWitness.lean` (`n = 4`).
* `pinned_run_all`: the same for every input of length `4 ≤ n ≤ 2^46 − 2^14` (`EntryWitnessAll.lean`).
-/

set_option autoImplicit false

namespace FPLean.Kernels.SVE128

open FPLean.TorchSum FPLean.Spikes.Integration

theorem regionFactsOpen_pinned : RegionFactsOpen pinnedCode where
  pro1 := pro1_field pinned_pro1
  pro2 := pro2_field pinned_pro2
  sideLp := sideLp_field pinned_sideLp
  pro3 := pro3_field pinned_pro3
  left1 := left1_field pinned_left1
  left2 := left2_field pinned_left2
  left3 := left3_field pinned_left3
  leftLoop := leftLoop_field pinned_leftLoop
  sideNoLeft := sideNoLeft_field pinned_sideNoLeft
  comb2 := comb2_field pinned_comb2
  vtLoop := vtLoop_field pinned_vtLoop
  vtIdx := vtIdx_field pinned_vtIdx
  sideNoVt := sideNoVt_field pinned_sideNoVt
  fold := fold_field pinned_fold
  sveTail := sveTail_field pinned_sveTail
  store := store_field pinned_store
  sideSmallN := sideSmallN_field pinned_sideSmallN
  sideNoBlk := sideNoBlk_field pinned_sideNoBlk

/-- **T1 for the pinned SVE128 binary** (statement approved at Checkpoint 2). -/
theorem visT1V2_SVE128_pinned : VisT1V2_SVE128 pinnedCode :=
  skeleton_open pinnedCode regionFactsOpen_pinned pinned_codeWords

/-- **Binary contract v2.2 for the pinned SVE128 binary** (proved; the statement is still PROPOSED). -/
theorem visContractV2_2_SVE128_pinned : V2_2.VisContractV2_2_SVE128 pinnedCode :=
  visContractV2_2_SVE128_of_visT1V2 pinnedCode visT1V2_SVE128_pinned

/-- The entry hypotheses can be met: from `wState` (`n = 4`) every run reaches the specified outcome. -/
theorem pinned_run : FPLean.Trusted.StepReachesExt Arm64.Program.pureMem
    (Specs.Dsl.SubroutineOutcome (V2.visSpec V2.visStackSVE128 wXs 0#32 (visT1PostV2 wXs 0#32))
      (0x2000#64, 0x3000#64, 0x4000#64) Specs.Dsl.emp wState) wState := by
  obtain ⟨h1, h2, _, h3, h4, h5, h6, h7⟩ := wState_hyps
  exact visT1V2_SVE128_pinned wXs 0#32 0x1000#64 h1 h2 _ _ _ h3 h4 h5 h6 h7

/-- For every input of length `4 ≤ n ≤ 2^46 − 2^14` and every initial output word there is an entry state
(`gState xs o`) that meets the hypotheses, and from it every run reaches the specified outcome. -/
theorem pinned_run_all (xs : List (BitVec 32)) (o : BitVec 32) (h4 : 4 ≤ xs.length)
    (hn : xs.length ≤ 2 ^ 46 - 2 ^ 14) : FPLean.Trusted.StepReachesExt Arm64.Program.pureMem
    (Specs.Dsl.SubroutineOutcome (V2.visSpec V2.visStackSVE128 xs o (visT1PostV2 xs o))
      (0x2000#64, 0x10000#64, 0x4000#64) Specs.Dsl.emp (gState xs o)) (gState xs o) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := gState_hyps xs o h4 hn
  exact visT1V2_SVE128_pinned xs o 0x1000#64 h1 h2 _ _ _ h3 h4 h5 h6 h7

end FPLean.Kernels.SVE128
