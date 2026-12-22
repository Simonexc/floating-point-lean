-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Skeleton.Adequacy

/-!
# Concrete machine states and deterministic runs for `sum`-shaped code

* `mkMem code xs`: `code` mapped `r-x` at `0x1000`, `floatBytes xs` mapped `rw-` at `0x2000`,
  nothing else mapped. `mkState code xs`: `pc = 0x1000`, `x0 = 0x2000`, `x1 = n`,
  `x30 = 0x4001` (an unaligned, hence non-executable, return sentinel), `sp = 0x10000`.
* `mkState_hyps`: such a state satisfies every hypothesis of `Specs.Dsl.subroutine_ok` for
  `sumDslSpec xs Q` (code loaded, `WellFormedEntry`, `AapcsEntry`, precondition with frame `emp`).
* `nextState`/`runOk`/`runN`: the deterministic successor under `Arm64.Step Program.pureMem`, and
  a kernel-decidable check that `k` steps stay `.Running`, never reach `pc = lr` and never fetch
  `SVC #0`. `stepReaches_runN` transports `StepReaches` along such a run; `stepReaches_final`
  concludes at a state whose fetch fails.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Skeleton

open Arm64 Arm64.Process AtomSep AtomSep.DslBridge
open FPLean.Spikes.Sum FPLean.Bridge FPLean.Lemmas

/-- `code` at `0x1000` (`r-x`), `floatBytes xs` at `0x2000` (`rw-`). -/
def mkMem (code : List (BitVec 8)) (xs : List (BitVec 32)) : Memory :=
  ⟨fun a =>
    if (a - 0x1000#64).toNat < code.length then
      some (some (Perm.rx, {}), code.getD (a - 0x1000#64).toNat 0#8)
    else if (a - 0x2000#64).toNat < (floatBytes xs).length then
      some (some (Perm.rw, {}), (floatBytes xs).getD (a - 0x2000#64).toNat 0#8)
    else none⟩

/-- Entry state for `sum(x = 0x2000, n = xs.length)` with return sentinel `0x4001`. -/
def mkState (code : List (BitVec 8)) (xs : List (BitVec 32)) : State :=
  { regs := ((RegFile.empty.write 0#5 0x2000#64).write 1#5 (BitVec.ofNat 64 xs.length)).write
      30#5 0x4001#64
    sp := 0x10000#64
    pc := 0x1000#64
    mem := mkMem code xs
    os := {} }

section
variable (code : List (BitVec 8)) (xs : List (BitVec 32))
  (hc : code.length ≤ 4096) (hd : (floatBytes xs).length ≤ 4096)
include hc hd

theorem mkMem_va : UserVaMappedMem (mkMem code xs) := by
  intro a hm
  show a.toNat < 2 ^ 48
  by_cases h1 : (a - 0x1000#64).toNat < code.length
  · bv_omega
  · by_cases h2 : (a - 0x2000#64).toNat < (floatBytes xs).length
    · bv_omega
    · simp only [mkMem, Mem.perm, h1, h2, ↓reduceIte] at hm
      simp at hm

theorem mkState_wf : Specs.Dsl.WellFormedEntry (mkState code xs) :=
  ⟨mkMem_va code xs hc hd,
    ⟨show (({} : LinuxOsState).sigPending &&& ~~~({} : LinuxOsState).sigMask) = 0#64 by decide,
     show (({} : LinuxOsState).sigPending &&& ~~~SIGABRT_MASK) = 0#64 by decide⟩, ⟨rfl, rfl, rfl⟩⟩

omit hd in
theorem mkMem_code : CodeAt code 0x1000#64 (mkMem code xs) := by
  intro i hi
  have e : (0x1000#64 + BitVec.ofNat 64 i - 0x1000#64).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  simp only [mkMem, Mem.perm, Mem.isLazyFree, Mem.read8, e, hi, ↓reduceIte,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp

/-- The ground heap owning the data bytes. -/
def dataHeap : GroundHeap :=
  { phys := fun a => if h : (a - 0x2000#64).toNat < (floatBytes xs).length then
      some (.rw ((floatBytes xs)[(a - 0x2000#64).toNat]'h)) else none }

theorem dataHeap_matches : (dataHeap xs).Matches (mkMem code xs) := by
  refine ⟨fun a c hc' => ?_, GroundHeap.empty_ghostValid⟩
  simp only [dataHeap] at hc'
  split at hc'
  · rename_i h
    cases hc'
    have hn : ¬ (a - 0x1000#64).toNat < code.length := by bv_omega
    simp only [mkMem, Mem.perm, Mem.isLazyFree, Mem.read8, hn, h, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    simp
  · cases hc'

omit hc hd in
theorem mkState_sig : SigStateInvState (mkState code xs) :=
  ⟨show (({} : LinuxOsState).sigPending &&& ~~~({} : LinuxOsState).sigMask) = 0#64 by decide,
   show (({} : LinuxOsState).sigPending &&& ~~~SIGABRT_BIT) = 0#64 by decide, rfl⟩

theorem mkState_pre :
    Specs.Dsl.SepProp.Satisfies (Specs.Dsl.SepProp.sepConj (sumPre xs 0x2000#64 (mkState code xs))
      Specs.Dsl.emp) (mkState code xs).mem := by
  have hat : GroundHoldsAt (mkState code xs) (dataHeap xs)
      (ptsTo 0x2000#64 .full (floatBytes xs) ∗ emp) := by
    rw [sepConj_emp]
    exact GroundHoldsExact.to_holdsAt (mkMem_va code xs hc hd) (mkState_sig code xs)
      (dataHeap_matches code xs hc hd) (GroundHoldsExact.ptsTo_full _ _ (by omega))
  obtain ⟨h1, g2, _, hsub, hpts, _⟩ := peel_ptsTo_full_to_pointsToBytes hat
  have hm1 : h1.Matches (mkMem code xs) :=
    (toGroundHeap_matches_iff _ _).mp
      (GroundHeap.sub_matches (GroundHeap.sub_trans (gh_sub_union_left _ _) hsub)
        (dataHeap_matches code xs hc hd))
  have hlen : 4 * xs.length ≤ 4096 := by rw [floatBytes_length] at hd; exact hd
  refine ⟨h1, ⟨h1, Specs.Dsl.Heap.empty, ?_, ?_, ?_, rfl⟩, hm1⟩
  · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
      fun _ _ _ _ hc' => by
        rcases hc' with ⟨_, hf⟩ | ⟨ha, _⟩
        · dsimp only [Specs.Dsl.Heap.empty] at hf; cases hf
        · dsimp only [Specs.Dsl.Heap.empty] at ha; cases ha⟩
  · cases h1 with
    | mk p a f =>
      dsimp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.empty]
      congr 1
      · funext x; cases p x <;> rfl
      · funext x; cases a x <;> rfl
      · funext x k; cases f x k <;> rfl
  · refine ⟨Specs.Dsl.Heap.empty, h1, dsl_disjoint_empty_left h1, (dsl_union_empty_left h1).symm,
      ⟨rfl, ?_⟩, hpts⟩
    refine ⟨rfl, rfl, ?_⟩
    show 8192 + 4 * xs.length ≤ 2 ^ 64
    omega

end

theorem mkState_aapcs (code : List (BitVec 8)) (xs : List (BitVec 32)) :
    Specs.Dsl.AapcsEntry (mkState code xs) 0x1000#64 :=
  ⟨rfl, rfl, show ((0x10000#64 &&& 0b1111#64) == 0#64) = true by decide⟩

/-! ## Deterministic runs -/

/-- The unique `Step Program.pureMem` successor of a `.Running` state whose fetch is not `SVC #0`. -/
def nextState (s : State) : State :=
  match Program.pureMem.fetchMem s.mem s.pc with
  | some i => execInstPure i s
  | none => { s with status := .Halted }

/-- `k` deterministic steps. -/
def runN : Nat → State → State
  | 0, s => s
  | k + 1, s => runN k (nextState s)

/-- The first `k` states of the run are `.Running`, not at `pc = lr`, and do not fetch `SVC #0`. -/
def runOk (lr : BitVec 64) : Nat → State → Bool
  | 0, _ => true
  | k + 1, s =>
    (decide (s.pc ≠ lr) && decide (s.status = .Running) &&
      decide (Program.pureMem.fetchMem s.mem s.pc ≠ some (.system false 0#16))) &&
      runOk lr k (nextState s)

theorem step_nextState {s : State} (hrun : s.status = .Running)
    (hns : Program.pureMem.fetchMem s.mem s.pc ≠ some (.system false 0#16)) :
    Step Program.pureMem s (nextState s) := by
  unfold nextState
  split
  · rename_i i hf
    exact Step.exec hrun hf (fun h => hns (by rw [hf, h]))
  · rename_i hf
    exact Step.halt_unmapped hrun hf

theorem stepReaches_runN {done : State → Prop} {lr : BitVec 64}
    (hdone : ∀ u, done u → u.pc = lr) :
    ∀ (k : Nat) (s : State), StepReaches Program.pureMem done s → runOk lr k s = true →
      StepReaches Program.pureMem done (runN k s) := by
  intro k
  induction k with
  | zero => intro s h _; exact h
  | succ k ih =>
    intro s h hok
    simp only [runOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hpc, hrun⟩, hns⟩, hrest⟩ := hok
    cases h with
    | here hd => exact absurd (hdone _ hd) hpc
    | step _ _ hnext => exact ih _ (hnext _ (step_nextState hrun hns)) hrest

/-- At a state whose fetch fails, `StepReaches` can only hold by being done already (the next state
is `.Halted`, which is neither done nor able to step). -/
theorem stepReaches_final {done : State → Prop} {s : State}
    (hdone : ∀ u, done u → u.status = .Running)
    (hf : Program.pureMem.fetchMem s.mem s.pc = none)
    (h : StepReaches Program.pureMem done s) : done s := by
  cases h with
  | here hd => exact hd
  | step hrun _ hnext =>
    have h2 := hnext _ (Step.halt_unmapped hrun hf)
    cases h2 with
    | here hd => exact absurd (hdone _ hd) (by simp)
    | step hrun2 _ _ => cases hrun2

/-- Outcomes of `sumDslSpec xs Q` (no panic/exit/OOM clauses): returned, and `Q` holds. -/
theorem outcome_returned {xs : List (BitVec 32)} {Q : State → State → Prop} {x : BitVec 64}
    {R : Specs.Dsl.SepProp} {s0 sf : State}
    (h : Specs.Dsl.SubroutineOutcomeWith .sysv (sumDslSpec xs Q) x R s0 sf) :
    Specs.Dsl.Returned s0 sf ∧ Q s0 sf := by
  rcases h with ⟨hret, _, hpost⟩ | ⟨_, hpan⟩ | ⟨_, _, hex⟩ | ⟨_, hoom⟩
  · obtain ⟨_, ⟨_, _, _, _, ⟨_, _, _, _, ⟨_, hQ⟩, _⟩, _⟩, _⟩ := hpost
    exact ⟨hret, hQ⟩
  · obtain ⟨_, ⟨_, _, _, _, ⟨_, hf⟩, _⟩, _⟩ := hpan; exact hf.elim
  · obtain ⟨_, ⟨_, _, _, _, ⟨_, hf⟩, _⟩, _⟩ := hex; exact hf.elim
  · obtain ⟨_, ⟨_, _, _, _, ⟨_, hf⟩, _⟩, _⟩ := hoom; exact hf.elim

/-- From `subroutine_ok` for `code` loaded at `0x1000` and a `K`-step concrete run of
`mkState code xs` that ends at the sentinel without returning earlier: the post `Q` holds at
`runN K (mkState code xs)`. -/
theorem post_of_subroutine_ok (code : List (BitVec 8)) (xs : List (BitVec 32))
    (hc : code.length ≤ 4096) (hd : (floatBytes xs).length ≤ 4096)
    (Q : State → State → Prop) (K : Nat)
    (hok : Specs.Dsl.subroutine_ok (CodeAt code 0x1000#64) 0x1000#64 (sumDslSpec xs Q))
    (hrun : runOk 0x4001#64 K (mkState code xs) = true)
    (hfin : Program.pureMem.fetchMem (runN K (mkState code xs)).mem
      (runN K (mkState code xs)).pc = none) :
    Q (mkState code xs) (runN K (mkState code xs)) := by
  have hr := hok 0x2000#64 Specs.Dsl.emp (mkState code xs) (mkState_aapcs code xs)
    (mkState_wf code xs hc hd) (mkMem_code code xs hc) (mkState_pre code xs hc hd)
  have hdone_pc : ∀ u, Specs.Dsl.SubroutineOutcomeWith .sysv (sumDslSpec xs Q) 0x2000#64
      Specs.Dsl.emp (mkState code xs) u → u.pc = 0x4001#64 :=
    fun u hu => (outcome_returned hu).1.1
  have hdone_run : ∀ u, Specs.Dsl.SubroutineOutcomeWith .sysv (sumDslSpec xs Q) 0x2000#64
      Specs.Dsl.emp (mkState code xs) u → u.status = .Running :=
    fun u hu => (outcome_returned hu).1.2.2
  exact (outcome_returned (stepReaches_final hdone_run hfin
    (stepReaches_runN hdone_pc K _ hr hrun))).2

end FPLean.Skeleton
