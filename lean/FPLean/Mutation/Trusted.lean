import FPLean.Mutation.Run
import FPLean.Mutation.Model
import FPLean.Skeleton.ConcreteRun

/-!
# Mutation smoke in trusted vocabulary: the binary mutants violate the trusted statements

`SkeletonFor code` / `T1For code` are `SkeletonSumTrusted` / `SumT1Trusted`
(`Skeleton/SpecTrusted.lean`) with the code bytes replaced by `code`
(`skeletonFor_sum : SkeletonFor sumCodeBytes` and `t1For_sum : T1For sumCodeBytes` are the proved
theorems). For each binary mutant we prove `¬ SkeletonFor mCode` (m1, m2, m4) or `¬ T1For mCode`
(m3, NaN payloads, invisible to the real-number post) **in the trusted semantics**: the concrete
state `mkState mCode xs` satisfies all hypotheses of `subroutine_ok`, the deterministic
`Arm64.Step Program.pureMem` run from it (evaluated in the kernel by `decide +kernel`, `K` steps)
returns with a value violating the post, and `post_of_subroutine_ok` turns `subroutine_ok` into
that post at the returned state — contradiction.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.Mutation

open Arm64 Arm64.Process FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas FPLean.Skeleton

/-- `SkeletonSumTrusted` for arbitrary code bytes. -/
def SkeletonFor (code : List (BitVec 8)) : Prop :=
  ∀ (xs : List (BitVec 32)) (entry : BitVec 64), SumAdmissible xs → EntryOk entry →
    Specs.Dsl.subroutine_ok (CodeAt code entry) entry (sumDslSpec xs (sumRealPost xs))

/-- `SumT1Trusted` for arbitrary code bytes. -/
def T1For (code : List (BitVec 8)) : Prop :=
  ∀ (xs : List (BitVec 32)) (entry : BitVec 64), EntryOk entry →
    Specs.Dsl.subroutine_ok (CodeAt code entry) entry (sumDslSpec xs (sumT1Post xs))

theorem skeletonFor_sum : SkeletonFor sumCodeBytes := fun xs entry hadm hE =>
  skeleton_sum_trusted xs entry hadm hE

theorem t1For_sum : T1For sumCodeBytes := fun xs entry hE => sum_T1_trusted xs entry hE

def m1Code : List (BitVec 8) := [0x2f00e400#32, 0xb40000a1#32, 0xbc404401#32, 0xf1000421#32,
  0x1e213800#32, 0x54ffffa1#32, 0xd65f03c0#32].flatMap Arm64.leBytes32
def m2Code : List (BitVec 8) := [0x2f00e400#32, 0xd1000421#32, 0xb40000a1#32, 0xbc404401#32,
  0xf1000421#32, 0x1e212800#32, 0x54ffffa1#32, 0xd65f03c0#32].flatMap Arm64.leBytes32
def m3Code : List (BitVec 8) := [0x2f00e400#32, 0xb40000a1#32, 0xbc404401#32, 0xf1000421#32,
  0x1e202820#32, 0x54ffffa1#32, 0xd65f03c0#32].flatMap Arm64.leBytes32
def m4Code : List (BitVec 8) := [0x2f00e400#32, 0xb40000a1#32, 0xbc404401#32, 0xf1000421#32,
  0x1e212801#32, 0x54ffffa1#32, 0xd65f03c0#32].flatMap Arm64.leBytes32

/-- The code lists are the bytes of the committed mutant objects (Lean atoms). -/
theorem mCode_eq : m1Code = m1Atom.bytes ∧ m2Code = m2Atom.bytes ∧ m3Code = m3Atom.bytes ∧
    m4Code = m4Atom.bytes :=
  ⟨m1Atom_bytes.symm, m2Atom_bytes.symm, m3Atom_bytes.symm, m4Atom_bytes.symm⟩

theorem entryOk_1000 : EntryOk 0x1000#64 := ⟨by decide, by decide⟩

theorem zeroExtend_inj {a b : BitVec 32} (h : a.zeroExtend 128 = b.zeroExtend 128) : a = b := by
  have := congrArg (BitVec.truncate 32) h
  simpa using this

/-! ### Concrete runs (kernel evaluation of the trusted `execInstPure`) -/

theorem m1_trace : runOk 0x4001#64 15 (mkState m1Code ce123) = true ∧
    Program.pureMem.fetchMem (runN 15 (mkState m1Code ce123)).mem
      (runN 15 (mkState m1Code ce123)).pc = none ∧
    (runN 15 (mkState m1Code ce123)).readVReg128 0#5 = (0xC0C00000#32).zeroExtend 128 := by
  decide +kernel

theorem m2_trace : runOk 0x4001#64 12 (mkState m2Code ce123) = true ∧
    Program.pureMem.fetchMem (runN 12 (mkState m2Code ce123)).mem
      (runN 12 (mkState m2Code ce123)).pc = none ∧
    (runN 12 (mkState m2Code ce123)).readVReg128 0#5 = (0x40400000#32).zeroExtend 128 := by
  decide +kernel

theorem m3_trace : runOk 0x4001#64 11 (mkState m3Code ceNaN) = true ∧
    Program.pureMem.fetchMem (runN 11 (mkState m3Code ceNaN)).mem
      (runN 11 (mkState m3Code ceNaN)).pc = none ∧
    (runN 11 (mkState m3Code ceNaN)).readVReg128 0#5 = (0x7FC00002#32).zeroExtend 128 := by
  decide +kernel

theorem m4_trace : runOk 0x4001#64 15 (mkState m4Code ce123) = true ∧
    Program.pureMem.fetchMem (runN 15 (mkState m4Code ce123)).mem
      (runN 15 (mkState m4Code ce123)).pc = none ∧
    (runN 15 (mkState m4Code ce123)).readVReg128 0#5 = (0x00000000#32).zeroExtend 128 := by
  decide +kernel

/-- The original binary, same harness: on `ce123` it returns `6.0 = sumModel ce123`. -/
theorem orig_trace : runOk 0x4001#64 15 (mkState sumCodeBytes ce123) = true ∧
    Program.pureMem.fetchMem (runN 15 (mkState sumCodeBytes ce123)).mem
      (runN 15 (mkState sumCodeBytes ce123)).pc = none ∧
    (runN 15 (mkState sumCodeBytes ce123)).readVReg128 0#5 = (0x40C00000#32).zeroExtend 128 := by
  decide +kernel

/-! ### Kills -/

theorem m1_kill : ¬ SkeletonFor m1Code := by
  intro h
  obtain ⟨r, hv, hacc, _⟩ := post_of_subroutine_ok m1Code ce123 (by decide) (by decide) _ 15
    (h ce123 0x1000#64 ce123_admissible entryOk_1000) m1_trace.1 m1_trace.2.1
  rw [m1_trace.2.2] at hv
  rw [← zeroExtend_inj hv] at hacc
  exact m1_not_accurate hacc

theorem m2_kill : ¬ SkeletonFor m2Code := by
  intro h
  obtain ⟨r, hv, hacc, _⟩ := post_of_subroutine_ok m2Code ce123 (by decide) (by decide) _ 12
    (h ce123 0x1000#64 ce123_admissible entryOk_1000) m2_trace.1 m2_trace.2.1
  rw [m2_trace.2.2] at hv
  rw [← zeroExtend_inj hv] at hacc
  exact m2_not_accurate hacc

theorem m3_kill : ¬ T1For m3Code := by
  intro h
  obtain ⟨hv, _⟩ := post_of_subroutine_ok m3Code ceNaN (by decide) (by decide) _ 11
    (h ceNaN 0x1000#64 entryOk_1000) m3_trace.1 m3_trace.2.1
  rw [m3_trace.2.2] at hv
  exact m3_differs (zeroExtend_inj hv)

theorem m4_kill : ¬ SkeletonFor m4Code := by
  intro h
  obtain ⟨r, hv, hacc, _⟩ := post_of_subroutine_ok m4Code ce123 (by decide) (by decide) _ 15
    (h ce123 0x1000#64 ce123_admissible entryOk_1000) m4_trace.1 m4_trace.2.1
  rw [m4_trace.2.2] at hv
  rw [← zeroExtend_inj hv] at hacc
  exact m4_not_accurate hacc

/-! ### Model mutants, killed by the real binary in the trusted semantics

`T1ModelFor model` is "the original `sum` binary returns `v0 = zeroExtend 128 (model xs)`" (the
`v0` part of `SumT1Trusted`, with `sumModel` replaced by `model`); `t1ModelFor_sumModel` holds,
and for the mutated models the original binary's concrete run refutes it. -/

/-- The `v0` part of `SumT1Trusted` with reference model `model`. -/
def T1ModelFor (model : List (BitVec 32) → BitVec 32) : Prop :=
  ∀ (xs : List (BitVec 32)) (entry : BitVec 64), EntryOk entry →
    Specs.Dsl.subroutine_ok (CodeAt sumCodeBytes entry) entry
      (sumDslSpec xs (fun _ sf => sf.readVReg128 0#5 = (model xs).zeroExtend 128))

theorem stepReaches_mono' {p q : State → Prop} {s : State} (hpq : ∀ u, p u → q u)
    (h : StepReaches Program.pureMem p s) : StepReaches Program.pureMem q s := by
  induction h with
  | here hd => exact .here (hpq _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem t1ModelFor_sumModel : T1ModelFor sumModel := by
  intro xs entry hE x R s0 ha hw hc hp
  refine stepReaches_mono' (fun u hd => ?_) (sum_T1_trusted xs entry hE x R s0 ha hw hc hp)
  rcases hd with ⟨hret, hcc, hpost⟩ | hpan | hex | hoom
  · refine Or.inl ⟨hret, hcc, ?_⟩
    obtain ⟨H, ⟨hA, hB, hd1, hu1, ⟨h1, h2, hd2, hu2, ⟨he, hQ⟩, hpts⟩, hR⟩, hm⟩ := hpost
    exact ⟨H, ⟨hA, hB, hd1, hu1, ⟨h1, h2, hd2, hu2, ⟨he, hQ.1⟩, hpts⟩, hR⟩, hm⟩
  · exact Or.inr (Or.inl hpan)
  · exact Or.inr (Or.inr (Or.inl hex))
  · exact Or.inr (Or.inr (Or.inr hoom))

theorem rev_trace : runOk 0x4001#64 15 (mkState sumCodeBytes ceRev) = true ∧
    Program.pureMem.fetchMem (runN 15 (mkState sumCodeBytes ceRev)).mem
      (runN 15 (mkState sumCodeBytes ceRev)).pc = none ∧
    (runN 15 (mkState sumCodeBytes ceRev)).readVReg128 0#5 = (0x3F800000#32).zeroExtend 128 := by
  decide +kernel

theorem negZero_trace : runOk 0x4001#64 7 (mkState sumCodeBytes ceNegZero) = true ∧
    Program.pureMem.fetchMem (runN 7 (mkState sumCodeBytes ceNegZero)).mem
      (runN 7 (mkState sumCodeBytes ceNegZero)).pc = none ∧
    (runN 7 (mkState sumCodeBytes ceNegZero)).readVReg128 0#5 = (0x00000000#32).zeroExtend 128 := by
  decide +kernel

theorem rev_kill : ¬ T1ModelFor sumModelRev := by
  intro h
  have hv := post_of_subroutine_ok sumCodeBytes ceRev (by decide) (by decide) _ 15
    (h ceRev 0x1000#64 entryOk_1000) rev_trace.1 rev_trace.2.1
  rw [rev_trace.2.2, ceRev_values.2] at hv
  exact absurd (zeroExtend_inj hv) (by decide)

theorem negZero_kill : ¬ T1ModelFor sumModelNegZero := by
  intro h
  have hv := post_of_subroutine_ok sumCodeBytes ceNegZero (by decide) (by decide) _ 7
    (h ceNegZero 0x1000#64 entryOk_1000) negZero_trace.1 negZero_trace.2.1
  rw [negZero_trace.2.2, ceNegZero_values.2] at hv
  exact absurd (zeroExtend_inj hv) (by decide)

end FPLean.Mutation
