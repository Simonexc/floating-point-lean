import FPLean.Spikes.VSum.Atoms
import FPLean.Spikes.VSum.Lemmas

/-!
# ProofLib segments of `vsum` (untrusted, proved over AlphaProof's `Arm64.Step` via ProofLib)

Every segment is a ProofLib `Reaches` judgment that never executes the extension word at `+0x30`:
it either stops *at* `+0x30` (post `⌜pc' = base + 0x30⌝ ∗ …`) or returns. `Glue.lean`/`Proof.lean`
turn them into `StepReachesExt` facts with ProofLib's adequacy theorem and cross `+0x30` with the
trusted `execFaddV4S`.

* `vsum_tail_loop`: scalar tail loop `+0xcc..+0xd8` and `ret`, by induction on the remaining count;
* `vsum_fold`: lane fold `+0x3c..+0x54`, the (dead) unrolled path, the tail set-up, then the tail loop;
* `vsum_segA`: entry `+0x00` to the first `+0x30` (n ≥ 4) or through the fold to `ret` (n < 4);
* `vsum_segB`: from `+0x34` (just after the vector `FADD`) back to `+0x30` or out through the fold.
-/

set_option autoImplicit false
set_option Elab.async false

namespace FPLean.Spikes.VSum

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink FPLean.Spikes.Sum FPLean.Trusted

/-- Register-level result of a return: callee-saved preserved, `v0`, `fpsr`. -/
def RetRegs (xs : List (BitVec 32)) (rb0 rb' : MachineRegs) : Prop :=
  rb'.simd.v0 = (vsumModel xs).zeroExtend 128 ∧ rb'.fpsr = rb0.fpsr ||| vsumFlags xs

/-- Post-condition produced by `sym_ret` (the `AbiCallOk` return shape). -/
abbrev retPost (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac)
    (rb0 : MachineRegs) : BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = rb0.x30⌝ ∗
    sepExists fun rb' =>
      ⌜CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb'⌝ ∗ regsOwn rb' ∗
        ⌜RetRegs xs rb0 rb'⌝ ∗ CodeAtomLoaded vsumAtom pl ∗ ptsTo x dq (floatBytes xs)

/-- Number of full chunks. -/
abbrev nk (xs : List (BitVec 32)) : Nat := xs.length / 4

/-- Model state of the scalar tail after `m` tail elements. -/
def tailFold (xs : List (BitVec 32)) (m : Nat) : BitVec 32 × BitVec 32 :=
  ((xs.drop (4 * nk xs)).take m).foldl sumStep (laneFold (laneAcc xs (nk xs)))

theorem tailFold_succ (xs : List (BitVec 32)) (m : Nat) (h : 4 * nk xs + m < xs.length) :
    tailFold xs (m + 1) = sumStep (tailFold xs m) (xs[4 * nk xs + m]'h) := by
  unfold tailFold
  rw [List.take_add_one, List.foldl_append]
  rw [List.getElem?_drop, List.getElem?_eq_getElem h]
  rfl

theorem tailFold_full (xs : List (BitVec 32)) (m : Nat) (h : 4 * nk xs + m = xs.length) :
    tailFold xs m = vsumFull xs := by
  unfold tailFold vsumFull
  rw [List.take_of_length_le (by simp; omega)]

/-- Scalar tail loop at `+0xcc` with `r + 1` elements left, `i = 4k + m` consumed. -/
theorem vsum_tail_loop (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac)
    (rb0 : MachineRegs) (hbnd : x.toNat + 4 * xs.length ≤ 2 ^ 64) :
    ∀ (r m : Nat) (a8 a9 a10 a11 : BitVec 64) (p : PState) (f : BitVec 32) (s t1 t2 : BitVec 128),
      4 * nk xs + m + (r + 1) = xs.length → a8 = BitVec.ofNat 64 (r + 1) →
      a9 = x + BitVec.ofNat 64 (4 * (4 * nk xs + m)) →
      s = (tailFold xs m).1.zeroExtend 128 → f = rb0.fpsr ||| (tailFold xs m).2 →
      Reaches (fun _ => False) (pl.atomAddr vsumAtom.id + 0xcc#64)
        (CodeAtomLoaded vsumAtom pl ∗
          regsOwn { rb0 with x8 := a8, x9 := a9, x10 := a10, x11 := a11,
                             pstate := p, fpsr := f,
                             simd := { rb0.simd with v0 := s, v1 := t1, v2 := t2 } } ∗
          ptsTo x dq (floatBytes xs))
        (retPost pl xs x dq rb0) := by
  intro r
  induction r with
  | zero =>
    intro m a8 a9 a10 a11 p f s t1 t2 hlen ha8 ha9 hs hf
    subst ha8 ha9 hs hf
    have hb : 4 * (4 * nk xs + m) + 4 ≤ (floatBytes xs).length := by rw [floatBytes_length]; omega
    sym_steps!
    sym_ret
    have hi : 4 * nk xs + m < xs.length := by omega
    rw [readSlice_floatBytes xs _ hi]
    have e := tailFold_succ xs m hi
    rw [tailFold_full xs (m + 1) (by omega)] at e
    unfold RetRegs vsumModel vsumFlags
    simp only [e, sumStep_eq, evalFp2Op32_add, evalFp2OpFlags32_add, BitVec.or_assoc]
    exact ⟨trivial, trivial⟩
  | succ r ih =>
    intro m a8 a9 a10 a11 p f s t1 t2 hlen ha8 ha9 hs hf
    subst ha8 ha9 hs hf
    have hb : 4 * (4 * nk xs + m) + 4 ≤ (floatBytes xs).length := by rw [floatBytes_length]; omega
    have hi : 4 * nk xs + m < xs.length := by omega
    sym_steps!
    rw [readSlice_floatBytes xs _ hi]
    sym_branch hbr
    · refine ih (m + 1) _ _ _ _ _ _ _ _ _ (by omega) ?_ ?_ ?_ ?_
      · bv_omega
      · rw [show 4 * (4 * nk xs + (m + 1)) = 4 * (4 * nk xs + m) + 4 by omega]
      · simp only [tailFold_succ xs m hi, sumStep_eq, evalFp2Op32_add]
      · simp only [tailFold_succ xs m hi, sumStep_eq, evalFp2OpFlags32_add, BitVec.or_assoc]
    · exfalso
      have hk : r + 1 + 1 < 2 ^ 64 := by rw [floatBytes_length] at hb; omega
      have h1 : BitVec.ofNat 64 (r + 1 + 1) = 1#64 := by simpa using hbr
      have h2 := congrArg BitVec.toNat h1
      simp [Nat.mod_eq_of_lt hk] at h2

theorem tailFold_zero (xs : List (BitVec 32)) : tailFold xs 0 = laneFold (laneAcc xs (nk xs)) := by
  simp [tailFold]

/-- Lane fold `+0x3c`, then either `ret` (n = 4k) or the scalar tail. -/
theorem vsum_fold (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac)
    (rb0 : MachineRegs) (hx0 : rb0.x0 = x) (hx1 : rb0.x1 = BitVec.ofNat 64 xs.length)
    (hbnd : x.toNat + 4 * xs.length ≤ 2 ^ 64)
    (a8 a9 a10 a11 : BitVec 64) (p : PState) (f : BitVec 32) (acc t1 : BitVec 128)
    (ha8 : a8 = BitVec.ofNat 64 (4 * nk xs)) (hacc : acc = (laneAcc xs (nk xs)).toV)
    (hf : f = rb0.fpsr ||| (laneAcc xs (nk xs)).flags) :
    Reaches (fun _ => False) (pl.atomAddr vsumAtom.id + 0x3c#64)
      (CodeAtomLoaded vsumAtom pl ∗
        regsOwn { rb0 with x8 := a8, x9 := a9, x10 := a10, x11 := a11, pstate := p, fpsr := f,
                           simd := { rb0.simd with v0 := acc, v1 := t1 } } ∗
        ptsTo x dq (floatBytes xs))
      (retPost pl xs x dq rb0) := by
  subst ha8 hacc hf
  have hn : xs.length < 2 ^ 62 + 1 := by omega
  sym_steps
  simp only [trunc_trunc_eq_lane0, extract_trunc_eq_lane1, trunc_dup20_eq_lane2,
    trunc_dup28_eq_lane3, (lane32_toV _).1, (lane32_toV _).2.1, (lane32_toV _).2.2.1,
    (lane32_toV _).2.2.2]
  have hk4 : 4 * nk xs ≤ xs.length := by unfold nk; omega
  have hk4' : xs.length < 4 * nk xs + 4 := by unfold nk; omega
  sym_branch hbr
  · -- n = 4k: no tail
    rw [hx1] at hbr
    have hle : xs.length ≤ 4 * nk xs := by
      have h := of_decide_eq_true hbr
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h
      exact h
    sym_ret
    have e : vsumFull xs = laneFold (laneAcc xs (nk xs)) := by
      unfold vsumFull
      rw [List.drop_of_length_le (by omega)]
      rfl
    unfold RetRegs vsumModel vsumFlags
    simp only [e, laneFold, add32, evalFp2Op32_add, evalFp2OpFlags32_add, fpAdd32_eq,
      fpAdd32Flags_eq, BitVec.or_assoc]
    exact ⟨rfl, rfl⟩
  · rw [hx1] at hbr
    have hlt : 4 * nk xs < xs.length := by
      have h := of_decide_eq_false hbr
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h
      omega
    sym_steps
    sym_branch hbr2
    · sym_steps
      refine vsum_tail_loop pl xs x dq rb0 hbnd (xs.length - 4 * nk xs - 1) 0 _ _ _ _ _ _ _ _ _
        (by omega) ?_ ?_ ?_ ?_
      · rw [hx1]; bv_omega
      · rw [hx0]; bv_omega
      · rw [tailFold_zero]; simp only [laneFold, add32, evalFp2Op32_add, fpAdd32_eq]; rfl
      · rw [tailFold_zero]
        simp only [laneFold, add32, evalFp2OpFlags32_add, fpAdd32_eq, fpAdd32Flags_eq,
          BitVec.or_assoc]
        rfl
    · exfalso
      have h := of_decide_eq_false hbr2
      rw [hx1] at h
      bv_omega

/-! ## Segment post-condition: stop at the vector `FADD` (`+0x30`) or return -/

/-- The 16-byte chunk `j` as loaded by `ldr q1`. -/
def chunkV (xs : List (BitVec 32)) (j : Nat) : BitVec 128 :=
  word128OfBytesLE (Pure.readSlice (floatBytes xs) (16 * j) 16) 0

/-- Registers in the vector loop: `x8..x11`, the `cmp x11, x1` flags, `fpsr`, `v0` (accumulator)
    and `v1` (chunk); everything else is the entry file `rb0`. -/
def loopR (rb0 : MachineRegs) (a8 a9 a10 a11 : BitVec 64) (f : BitVec 32) (acc t : BitVec 128) :
    MachineRegs :=
  { rb0 with x8 := a8, x9 := a9, x10 := a10, x11 := a11, pstate := subPState a11 rb0.x1, fpsr := f,
             simd := { rb0.simd with v0 := acc, v1 := t } }

/-- Loop variables of iteration `j` (`a8 = i + 4`, `a9 = i`, `a10 = x + 4i + 16`, `a11 = i + 8`,
    `t` = chunk `j`, `i = 4j`). -/
def LoopVars (xs : List (BitVec 32)) (rb0 : MachineRegs) (j : Nat) (a8 a9 a10 a11 : BitVec 64)
    (t : BitVec 128) : Prop :=
  4 * j + 4 ≤ xs.length ∧ a8 = BitVec.ofNat 64 (4 * j + 4) ∧ a9 = BitVec.ofNat 64 (4 * j) ∧
    a10 = rb0.x0 + BitVec.ofNat 64 (16 * j + 16) ∧ a11 = BitVec.ofNat 64 (4 * j + 8) ∧
    t = chunkV xs j

/-- At `+0x30` of iteration `j`, before the vector `FADD`: accumulator = lanes after `j` chunks. -/
def LoopAt (xs : List (BitVec 32)) (rb0 : MachineRegs) (j : Nat) (rb : MachineRegs) : Prop :=
  ∃ a8 a9 a10 a11 f acc t, rb = loopR rb0 a8 a9 a10 a11 f acc t ∧
    f = rb0.fpsr ||| (laneAcc xs j).flags ∧ acc = (laneAcc xs j).toV ∧
    LoopVars xs rb0 j a8 a9 a10 a11 t

/-- Pure part of a segment end: at `+0x30` in iteration `jn`, or returned. -/
def VReg (pl : LinkPlacement) (xs : List (BitVec 32)) (rb0 : MachineRegs) (jn : Nat) (pc' : BitVec 64)
    (rb' : MachineRegs) : Prop :=
  (pc' = pl.atomAddr vsumAtom.id + 0x30#64 ∧ LoopAt xs rb0 jn rb') ∨
    (pc' = rb0.x30 ∧ CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb' ∧ RetRegs xs rb0 rb')

/-- Spatial part of every segment end: the code atom and the buffer. -/
abbrev segRes (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac) : SepProp :=
  CodeAtomLoaded vsumAtom pl ∗ ptsTo x dq (floatBytes xs)

/-- Segment post-condition (adequacy shape `∃ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R`). -/
abbrev segPost (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac)
    (rb0 : MachineRegs) (jn : Nat) : BitVec 64 → SepProp := fun pc' =>
  ∃ₛ rb', ⌜VReg pl xs rb0 jn pc' rb'⌝ ∗ regsOwn rb' ∗ segRes pl xs x dq

theorem retPost_segPost (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac)
    (rb0 : MachineRegs) (jn : Nat) (pc' : BitVec 64) :
    retPost pl xs x dq rb0 pc' ⊢ segPost pl xs x dq rb0 jn pc' := by
  refine pure_sepConj_elim_left fun hpc => ?_
  refine sepExists_elim fun rb' => ?_
  refine pure_sepConj_elim_left fun hcs => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  rw [sepConj_left_comm]
  refine pure_sepConj_elim_left fun hret => ?_
  exact pure_sepConj_intro_left (Or.inr ⟨hpc, hcs, hret⟩) Entails.rfl

/-- Stop a segment at `+0x30`. -/
theorem stop_at_fadd (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac)
    (rb0 rb : MachineRegs) (j : Nat) (h : LoopAt xs rb0 j rb) :
    Reaches (fun _ => False) (pl.atomAddr vsumAtom.id + 0x30#64)
      (CodeAtomLoaded vsumAtom pl ∗ regsOwn rb ∗ ptsTo x dq (floatBytes xs))
      (segPost pl xs x dq rb0 j) := by
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine Entails.trans ?_ (sepExists_intro _ rb)
  refine pure_sepConj_intro_left (Or.inl ⟨rfl, h⟩) ?_
  rw [sepConj_left_comm]
  exact Entails.rfl

theorem laneAcc_zero (xs : List (BitVec 32)) : laneAcc xs 0 = Acc.zero := rfl

theorem laneAcc_succ (xs : List (BitVec 32)) (j : Nat) :
    laneAcc xs (j + 1) = chunkStep xs (laneAcc xs j) j := by
  unfold laneAcc
  rw [List.range_succ, List.foldl_append]
  rfl

/-- **Segment A**: entry to the first `+0x30` (n ≥ 4) or to `ret` (n < 4). -/
theorem vsum_segA (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac)
    (rb0 : MachineRegs) (hx0 : rb0.x0 = x) (hx1 : rb0.x1 = BitVec.ofNat 64 xs.length)
    (hbnd : x.toNat + 4 * xs.length ≤ 2 ^ 64) :
    Reaches (fun _ => False) (pl.atomAddr vsumAtom.id)
      (CodeAtomLoaded vsumAtom pl ∗ regsOwn rb0 ∗ ptsTo x dq (floatBytes xs))
      (segPost pl xs x dq rb0 0) := by
  have hn : xs.length < 2 ^ 62 + 1 := by omega
  sym_steps
  sym_branch hbr
  · rw [hx1] at hbr
    have h4 : 4 ≤ xs.length := by
      have h := of_decide_eq_true hbr
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64)] at h
      simpa using h
    have hb : 16 * 0 + 16 ≤ (floatBytes xs).length := by rw [floatBytes_length]; omega
    sym_steps
    refine stop_at_fadd pl xs x dq rb0 _ 0 ?_
    refine ⟨_, _, _, _, _, _, _, rfl, ?_, ?_, h4, rfl, rfl, rfl, rfl, rfl⟩
    · simp [laneAcc_zero, Acc.zero]
    · rw [laneAcc_zero]; decide
  · rw [hx1] at hbr
    have h4 : xs.length < 4 := by
      have h := of_decide_eq_false hbr
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64)] at h
      simpa using h
    have hk : nk xs = 0 := by unfold nk; omega
    sym_steps to 0x3c
    refine Reaches.mono_post (retPost_segPost pl xs x dq rb0 _)
      (vsum_fold pl xs x dq rb0 hx0 hx1 hbnd _ _ _ _ _ _ _ _ ?_ ?_ ?_)
    · rw [hk]
    · rw [hk, laneAcc_zero]; decide
    · rw [hk]; simp [laneAcc_zero, Acc.zero]

/-- **Segment B**: from `+0x34` (after the vector `FADD` of iteration `j`) to the next `+0x30` or
    out through the fold to `ret`. -/
theorem vsum_segB (pl : LinkPlacement) (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac)
    (rb0 : MachineRegs) (hx0 : rb0.x0 = x) (hx1 : rb0.x1 = BitVec.ofNat 64 xs.length)
    (hbnd : x.toNat + 4 * xs.length ≤ 2 ^ 64) (j : Nat) (a8 a9 a10 a11 : BitVec 64) (t : BitVec 128)
    (hv : LoopVars xs rb0 j a8 a9 a10 a11 t) :
    Reaches (fun _ => False) (pl.atomAddr vsumAtom.id + 0x34#64)
      (CodeAtomLoaded vsumAtom pl ∗
        regsOwn (loopR rb0 a8 a9 a10 a11 (rb0.fpsr ||| (laneAcc xs (j + 1)).flags)
          (laneAcc xs (j + 1)).toV t) ∗
        ptsTo x dq (floatBytes xs))
      (segPost pl xs x dq rb0 (j + 1)) := by
  obtain ⟨hj, rfl, rfl, rfl, rfl, rfl⟩ := hv
  have hn : xs.length < 2 ^ 62 + 1 := by omega
  subst hx0
  unfold loopR
  sym_steps
  sym_branch hbr
  · rw [hx1] at hbr
    have h8 : 4 * j + 8 ≤ xs.length := by
      have h := of_decide_eq_true hbr
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4 * j + 8 < 2 ^ 64)] at h
      exact h
    have hb : 16 * j + 16 + 16 ≤ (floatBytes xs).length := by rw [floatBytes_length]; omega
    sym_steps! to 0x30
    refine stop_at_fadd pl xs rb0.x0 dq rb0 _ (j + 1) ?_
    refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · bv_omega
    · rw [show 4 * (j + 1) = 4 * j + 4 by omega]
    · rw [show 16 * (j + 1) + 16 = 16 * j + 16 + 16 by omega]
    · bv_omega
    · rw [chunkV, show 16 * (j + 1) = 16 * j + 16 by omega]
  · rw [hx1] at hbr
    have h8 : xs.length < 4 * j + 8 := by
      have h := of_decide_eq_false hbr
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4 * j + 8 < 2 ^ 64)] at h
      omega
    have hk : nk xs = j + 1 := by unfold nk; omega
    refine Reaches.mono_post (retPost_segPost pl xs rb0.x0 dq rb0 _)
      (vsum_fold pl xs rb0.x0 dq rb0 rfl hx1 hbnd _ _ _ _ _ _ _ _ ?_ ?_ ?_)
    · rw [hk, show 4 * (j + 1) = 4 * j + 4 by omega]
    · rw [hk]
    · rw [hk]

end FPLean.Spikes.VSum
