import FPLean.Kernels.TorchSum.Proofs.SVE128.KitMem
import FPLean.Kernels.TorchSum.Proofs.SVE128.KitLoop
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
import FPLean.Kernels.TorchSum.Proofs.SVE128.PinnedListing
import FPLean.Kernels.TorchSum.Proofs.SVE128.Final

/-! Build-time axiom gate for Phase 2 (as `FPLean/Spikes/Integration/AxiomCheck.lean`). -/

/--
info: 'FPLean.Kernels.SVE128.tr_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.tr_push

/--
info: 'FPLean.Kernels.SVE128.tr_strS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.tr_strS

/--
info: 'FPLean.Kernels.SVE128.keep_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.keep_out

/--
info: 'FPLean.Kernels.SVE128.loopG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.loopG

/--
info: 'FPLean.Kernels.SVE128.vtIdx_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.vtIdx_field

/--
info: 'FPLean.Kernels.SVE128.pinned_codeWords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.pinned_codeWords

/--
info: 'FPLean.Kernels.SVE128.pro1_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.pro1_field

/--
info: 'FPLean.Kernels.SVE128.pro2_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.pro2_field

/--
info: 'FPLean.Kernels.SVE128.sideLp_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.sideLp_field

/--
info: 'FPLean.Kernels.SVE128.pro3_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.pro3_field

/--
info: 'FPLean.Kernels.SVE128.sideSmallN_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.sideSmallN_field

/--
info: 'FPLean.Kernels.SVE128.sideNoBlk_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.sideNoBlk_field

/--
info: 'FPLean.Kernels.SVE128.left1_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.left1_field

/--
info: 'FPLean.Kernels.SVE128.left2_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.left2_field

/--
info: 'FPLean.Kernels.SVE128.left3_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.left3_field

/--
info: 'FPLean.Kernels.SVE128.leftLoop_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.leftLoop_field

/--
info: 'FPLean.Kernels.SVE128.sideNoLeft_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.sideNoLeft_field

/--
info: 'FPLean.Kernels.SVE128.sideNoVt_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.sideNoVt_field

/--
info: 'FPLean.Kernels.SVE128.comb2_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.comb2_field

/--
info: 'FPLean.Kernels.SVE128.vtLoop_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.vtLoop_field

/--
info: 'FPLean.Kernels.SVE128.fold_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.fold_field

/--
info: 'FPLean.Kernels.SVE128.sveTail_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.sveTail_field

/--
info: 'FPLean.Kernels.SVE128.store_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.store_field

/--
info: 'FPLean.Kernels.SVE128.wState_hyps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.wState_hyps

/--
info: 'FPLean.Kernels.SVE128.gState_hyps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.gState_hyps

/--
info: 'FPLean.Kernels.SVE128.visT1V2_SVE128_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.visT1V2_SVE128_pinned

/--
info: 'FPLean.Kernels.SVE128.visContractV2_2_SVE128_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.visContractV2_2_SVE128_pinned

/--
info: 'FPLean.Kernels.SVE128.pinned_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.pinned_run

/--
info: 'FPLean.Kernels.SVE128.pinned_run_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms FPLean.Kernels.SVE128.pinned_run_all
