-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Cascade.Steps
import FPLean.Spikes.SveTail.Block

/-!
# Spike B: generic runs (untrusted, proved)

* `foldRun`: a run of vector `FADD`s `dst k += src k`, `k ∈ ks`, at consecutive addresses, folding
  level `s` (in `src k`) into level `d` (in `dst k`). One lemma, by induction over `ks`, for every
  level of the cascade: the levels enter only through the register maps `src`, `dst` and the word
  map `W`, which each use discharges by `decide`.
* `movRun`: a run of `mov dst k, z` with `z` holding `v`.

Both are stated in continuation style over `StepReachesExt`, with the resulting register file given
by `regsAfter` (a fold of `upd`), whose lookups are `regsAfter_hit` / `regsAfter_miss`.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

namespace FPLean.Spikes.Cascade

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.SveTail FPLean.Spikes.Body

variable {OsExt VmExt : Type}

/-- The register file after writing `val k` to `dst k` for `k ∈ ks`, in order. -/
def regsAfter (dst : Nat → BitVec 5) (ks : List Nat) (val : Nat → BitVec 128)
    (vr : BitVec 5 → BitVec 128) : BitVec 5 → BitVec 128 :=
  ks.foldl (fun v k => upd v (dst k) (val k)) vr

theorem regsAfter_miss (dst : Nat → BitVec 5) (val : Nat → BitVec 128) (r : BitVec 5) :
    ∀ (ks : List Nat) (vr : BitVec 5 → BitVec 128), (∀ k ∈ ks, dst k ≠ r) →
      regsAfter dst ks val vr r = vr r := by
  intro ks
  induction ks with
  | nil => intro vr _; rfl
  | cons k ks ih =>
    intro vr h
    simp only [regsAfter, List.foldl_cons] at ih ⊢
    rw [ih _ (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))]
    have := h k List.mem_cons_self
    simp only [upd, Ne.symm this, ↓reduceIte]

theorem regsAfter_hit (dst : Nat → BitVec 5) (val : Nat → BitVec 128) :
    ∀ (ks : List Nat) (vr : BitVec 5 → BitVec 128) (k : Nat), k ∈ ks →
      (∀ k₁ ∈ ks, ∀ k₂ ∈ ks, dst k₁ = dst k₂ → k₁ = k₂) →
      regsAfter dst ks val vr (dst k) = val k := by
  intro ks
  induction ks with
  | nil => intro vr k hk; cases hk
  | cons k0 ks ih =>
    intro vr k hk hinj
    have hinj' : ∀ k₁ ∈ ks, ∀ k₂ ∈ ks, dst k₁ = dst k₂ → k₁ = k₂ := fun a ha b hb =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [regsAfter, List.foldl_cons] at ih ⊢
    by_cases hks : k ∈ ks
    · exact ih _ k hks hinj'
    · have hk0 : k = k0 := by
        rcases List.mem_cons.1 hk with h | h
        · exact h
        · exact absurd h hks
      subst hk0
      have := regsAfter_miss dst val (dst k) ks (upd vr (dst k) (val k)) (fun k' hk' he =>
        hks (hinj k' (List.mem_cons_of_mem _ hk') k List.mem_cons_self he ▸ hk'))
      simp only [regsAfter] at this
      rw [this]; simp [upd]

/-- Flags after the `FADD`s on accumulators `ks` of the fold `d + s`. -/
def runFlags (x : Nat → BitVec 32) (d s : List SumTree) (ks : List Nat) (fl : BitVec 32) : BitVec 32 :=
  ks.foldl (fun f k => f ||| colF x d s k) fl

/-- **A run of `FADD`s folding level `s` into level `d`**, for any level. -/
theorem foldRun [VmMeta VmExt] (prog : CpuProgram OsExt VmExt) (Q : CpuState OsExt VmExt → Prop)
    (s0 : CpuState OsExt VmExt) (base : BitVec 64) (W : Nat → BitVec 32)
    (gr : BitVec 5 → BitVec 64) (ps : PState) (x : Nat → BitVec 32) (d s : List SumTree)
    (hd : d.length = 32) (hs : s.length = 32) (src dst : Nat → BitVec 5) :
    ∀ (ks : List Nat) (j : Nat) (t : CpuState OsExt VmExt) (vr : BitVec 5 → BitVec 128) (fl : BitVec 32),
      (∀ i, i < ks.length → fetchWord s0.mem (pcAt base (j + i)) = some (W (j + i))) →
      (∀ i, i < ks.length →
        decodeExt (W (j + i)) = some (.faddV4S (src (ks.getD i 0)) (dst (ks.getD i 0)) (dst (ks.getD i 0)))) →
      (∀ k ∈ ks, k < 8) → ks.Nodup →
      (∀ k₁ ∈ ks, ∀ k₂ ∈ ks, dst k₁ = dst k₂ → k₁ = k₂) →
      (∀ k₁ ∈ ks, ∀ k₂ ∈ ks, src k₁ ≠ dst k₂) →
      (∀ k ∈ ks, vr (dst k) = accV x d k ∧ vr (src k) = accV x s k) →
      Tr s0 t (pcAt base j) gr vr fl ps →
      (∀ t', Tr s0 t' (pcAt base (j + ks.length)) gr
          (regsAfter dst ks (fun k => accV x (addVec d s) k) vr) (runFlags x d s ks fl) ps →
          StepReachesExt prog Q t') →
      StepReachesExt prog Q t := by
  intro ks
  induction ks with
  | nil =>
    intro j t vr fl _ _ _ _ _ _ _ h k
    exact k t h
  | cons k0 ks ih =>
    intro j t vr fl hf hdec hlt hnd hinj hsd hv h kont
    have hf0 : fetchWord t.mem t.pc = some (W j) := by
      rw [h.mem, h.pc]; simpa using hf 0 (by simp)
    have hd0 := hdec 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hd0
    refine StepReachesExt.ext_step h.run hf0 hd0 ?_
    obtain ⟨hA, hB⟩ := hv k0 List.mem_cons_self
    have h' := (tr_fold h (src k0) (dst k0) (dst k0) x d s k0 hd hs
      (hlt k0 List.mem_cons_self) hA hB).pc_eq (pcAt_succ base j)
    refine ih (j + 1) _ _ _ ?_ ?_ ?_ (List.nodup_cons.1 hnd).2 ?_ ?_ ?_ h' ?_
    · intro i hi
      have := hf (i + 1) (by simp; omega)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    · intro i hi
      have := hdec (i + 1) (by simp; omega)
      rwa [show j + (i + 1) = j + 1 + i by omega, List.getD_cons_succ] at this
    · exact fun k hk => hlt k (List.mem_cons_of_mem _ hk)
    · exact fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    · exact fun a ha b hb => hsd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    · intro k hk
      have hne : k ≠ k0 := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hk)
      have hk' := List.mem_cons_of_mem k0 hk
      have h1 : dst k0 ≠ dst k := fun e => hne (hinj k0 List.mem_cons_self k hk' e).symm
      have h2 : dst k0 ≠ src k := fun e => hsd k hk' k0 List.mem_cons_self e.symm
      obtain ⟨a1, a2⟩ := hv k hk'
      simp only [upd, Ne.symm h1, Ne.symm h2, ↓reduceIte]
      exact ⟨a1, a2⟩
    · intro t' ht'
      apply kont
      simpa [regsAfter, runFlags, List.foldl_cons, show j + 1 + ks.length = j + (ks.length + 1) by omega] using ht'

/-- **A run of register moves `mov (dst k), z`**, `z` holding `v` and not overwritten. -/
theorem movRun [VmMeta VmExt] (prog : CpuProgram OsExt VmExt) (Q : CpuState OsExt VmExt → Prop)
    (s0 : CpuState OsExt VmExt) (base : BitVec 64) (W : Nat → BitVec 32)
    (gr : BitVec 5 → BitVec 64) (ps : PState) (fl : BitVec 32) (z : BitVec 5) (v : BitVec 128)
    (dst : Nat → BitVec 5) :
    ∀ (ks : List Nat) (j : Nat) (t : CpuState OsExt VmExt) (vr : BitVec 5 → BitVec 128),
      (∀ i, i < ks.length → fetchWord s0.mem (pcAt base (j + i)) = some (W (j + i))) →
      (∀ i, i < ks.length → decode (W (j + i)) = some (iMovV z (dst (ks.getD i 0))) ∧
        decodeExt (W (j + i)) = none) →
      (∀ k ∈ ks, dst k ≠ z) → vr z = v →
      Tr s0 t (pcAt base j) gr vr fl ps →
      (∀ t', Tr s0 t' (pcAt base (j + ks.length)) gr (regsAfter dst ks (fun _ => v) vr) fl ps →
          StepReachesExt prog Q t') →
      StepReachesExt prog Q t := by
  intro ks
  induction ks with
  | nil =>
    intro j t vr _ _ _ _ h k
    exact k t h
  | cons k0 ks ih =>
    intro j t vr hf hdec hz hv h kont
    have hf0 : fetchWord t.mem t.pc = some (W j) := by
      rw [h.mem, h.pc]; simpa using hf 0 (by simp)
    have hd0 := hdec 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hd0
    refine reach_base h.run hf0 hd0.1 hd0.2 (iMovV_ns _ _) ?_
    have h' := (tr_movV' h z (dst k0) v hv).pc_eq (pcAt_succ base j)
    refine ih (j + 1) _ _ ?_ ?_ ?_ ?_ h' ?_
    · intro i hi
      have := hf (i + 1) (by simp; omega)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    · intro i hi
      have := hdec (i + 1) (by simp; omega)
      rwa [show j + (i + 1) = j + 1 + i by omega, List.getD_cons_succ] at this
    · exact fun k hk => hz k (List.mem_cons_of_mem _ hk)
    · have := hz k0 List.mem_cons_self
      simp only [upd, Ne.symm this, ↓reduceIte, hv]
    · intro t' ht'
      apply kont
      simpa [regsAfter, List.foldl_cons, show j + 1 + ks.length = j + (ks.length + 1) by omega] using ht'

end FPLean.Spikes.Cascade
