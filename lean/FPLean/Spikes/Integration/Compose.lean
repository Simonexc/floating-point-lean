-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Integration.Regions

/-!
# Integration skeleton: composing the region hypotheses (untrusted, proved)

`core`: from the function entry (`CutEntry`, with the memory facts `MemOK`, the entry output
value `OutIs E s.mem E.o` and the entry disjointness `Disj`), the fields of `RegionFacts` compose to one `StepReachesExt` fact ending in a
returned state (`CutRet`) whose output word holds `Rmain E` and whose FPSR is `FPSR₀ ||| Gmain E`,
with only frame bytes and the output word changed (`Keep E true`).

Covered here (all proved):
* every entry regime: `n < 96` (`sideSmallN`), small `lp` (`sideLp`), large `lp` (`pro2`), no full
  block (`sideNoBlk`), full blocks (the block loop, by induction on the blocks left), leftover rows
  or none (`sideNoLeft`), vector-tail steps or none (`sideNoVt`), scalar tail or none (`sideNoTail`);
* the model chain: the block loop computes `Schedule.blocks` step by step (`blocks` unfolds to one
  `blkRows`/`promote` step per iteration, definitionally); the empty cases agree with the general
  formula (`m / 2^lp = 0` for `n < 96`; zero rows, zero steps and an empty tail are identities);
* the FPSR OR across regions: each region ORs its own additions' flags into `f`; `Gmain E` is the
  OR in code order (associativity only).
-/

set_option autoImplicit false

namespace FPLean.Spikes.Integration

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade

/-! ## Frame transport -/

theorem keep_refl (E : Env) (b : Bool) (s : State) : Keep E b s s :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem keep_trans {E : Env} {b : Bool} {s t u : State} (h1 : Keep E b s t) (h2 : Keep E true t u) :
    Keep E true s u where
  perm a := (h2.perm a).trans (h1.perm a)
  mread a := (h2.mread a).trans (h1.mread a)
  lazy a := (h2.lazy a).trans (h1.lazy a)
  bytes a hf ho := by
    have ho' : ¬ E.out a := by simpa using ho
    exact (h2.bytes a hf (Or.inr ho')).trans (h1.bytes a hf (Or.inr ho'))
  hi i h1' h2' := (h2.hi i h1' h2').trans (h1.hi i h1' h2')

theorem keep_false_true {E : Env} {s t : State} (h : Keep E false s t) : Keep E true s t where
  perm := h.perm
  mread := h.mread
  lazy := h.lazy
  bytes a hf _ := h.bytes a hf (Or.inl rfl)
  hi := h.hi

theorem memOK_keep {code : List (BitVec 8)} {E : Env} {b : Bool} {s t : State}
    (hm : MemOK code E s.mem) (hd : Disj code E) (hk : Keep E b s t) : MemOK code E t.mem where
  codeAt i hi := by
    obtain ⟨p, l, v⟩ := hm.codeAt i hi
    obtain ⟨nf, no⟩ := hd.code i hi
    exact ⟨(hk.perm _).trans p, (hk.lazy _).trans l, (hk.bytes _ nf (Or.inr no)).trans v⟩
  ptr k hk' := by
    obtain ⟨p, l, v⟩ := hm.ptr k hk'
    obtain ⟨nf, no⟩ := hd.ptr k hk'
    exact ⟨by rw [hk.perm]; exact p, (hk.mread _).trans l, (hk.bytes _ nf (Or.inr no)).trans v⟩
  input k hk' := by
    obtain ⟨p, l, v⟩ := hm.input k hk'
    obtain ⟨nf, no⟩ := hd.input k hk'
    exact ⟨by rw [hk.perm]; exact p, (hk.mread _).trans l, (hk.bytes _ nf (Or.inr no)).trans v⟩
  outRW k hk' := by
    obtain ⟨p, l⟩ := hm.outRW k hk'
    exact ⟨(hk.perm _).trans p, (hk.mread _).trans l⟩
  frameRW a ha := by
    obtain ⟨p, l⟩ := hm.frameRW a ha
    exact ⟨(hk.perm _).trans p, (hk.mread _).trans l⟩
  align := hm.align
  place := hm.place
  spAl := hm.spAl

theorem outIs_keep {code : List (BitVec 8)} {E : Env} {s t : State} {v : BitVec 32}
    (hd : Disj code E) (hk : Keep E false s t) (h : OutIs E s.mem v) : OutIs E t.mem v :=
  fun k hk' => (hk.bytes _ (hd.out k hk') (Or.inl rfl)).trans (h k hk')

/-! ## Sequencing -/

/-- The goal of every stage: returned with flags `F`, output word `r`, frame-only changes. -/
def Fin (E : Env) (s : State) (F : BitVec 32) (r : BitVec 32) (t : State) : Prop :=
  Keep E true s t ∧ CutRet E F t ∧ OutIs E t.mem r

abbrev Reach (P : State → Prop) (s : State) : Prop := StepReachesExt Program.pureMem P s

theorem seq {code : List (BitVec 8)} {E : Env} {b : Bool} {pre post : State → Prop} {s : State}
    {F r : BitVec 32} (hR : Region code E b pre post) (hv : E.Valid) (hd : Disj code E)
    (hm : MemOK code E s.mem) (hp : pre s)
    (k : ∀ t, Keep E b s t → MemOK code E t.mem → post t → Reach (Fin E t F r) t) :
    Reach (Fin E s F r) s :=
  StepReachesExt.trans (hR s hv hd hm hp) fun t ⟨hk, hpt⟩ =>
    StepReachesExt.trans (k t hk (memOK_keep hm hd hk) hpt) fun _ ⟨hk', hret, hout⟩ =>
      StepReachesExt.here ⟨keep_trans hk hk', hret, hout⟩

/-- Memory facts threaded through the regions before the store: `MemOK` and `*out = o`. -/
def MemO (code : List (BitVec 8)) (E : Env) (mm : Memory) : Prop := MemOK code E mm ∧ OutIs E mm E.o

/-- `seq` for a region that writes no output: `*out = o` carries over (`outIs_keep`). -/
theorem seqO {code : List (BitVec 8)} {E : Env} {pre post : State → Prop} {s : State}
    {F r : BitVec 32} (hR : Region code E false pre post) (hv : E.Valid) (hd : Disj code E)
    (hm : MemO code E s.mem) (hp : pre s)
    (k : ∀ t, Keep E false s t → MemO code E t.mem → post t → Reach (Fin E t F r) t) :
    Reach (Fin E s F r) s :=
  seq hR hv hd hm.1 hp fun t hk hm' hpt => k t hk ⟨hm', outIs_keep hd hk hm.2⟩ hpt

theorem fin_eq {E : Env} {s : State} {F F' r r' : BitVec 32} (h : Reach (Fin E s F r) s)
    (hF : F = F') (hr : r = r') : Reach (Fin E s F' r') s := hF ▸ hr ▸ h

/-! ## Model and flag terms of the stages -/

def addFlag (E : Env) (v : SumTree) : BitVec 32 := (fpAdd fpFormat32 .RNE E.o (v.eval E.x)).2
/-- The scalar tail (`+0` then elements `4·iv … n-1`). -/
def faT (E : Env) : SumTree := addSeq .zero (4 * E.iv) (E.n - 4 * E.iv)
def Gfold (E : Env) (ps : List SumTree) : BitVec 32 :=
  foldFlags3 E.x ps ||| seqFlags E.x .zero (4 * E.iv) (E.n - 4 * E.iv) |||
    hsumFlags E.x (foldAcc .neonWheel ps) (faT E) ||| addFlag E (hsum (foldAcc .neonWheel ps) (faT E))
def Rfold (E : Env) (ps : List SumTree) : BitVec 32 :=
  add32 E.o ((hsum (foldAcc .neonWheel ps) (faT E)).eval E.x)
def ps1 (E : Env) (ps : List SumTree) : List SumTree := vecTail .neonWheel ps (8 * E.m) E.nT
def Gvt (E : Env) (ps : List SumTree) : BitVec 32 := vtFlags E.x ps (8 * E.m) E.nT ||| Gfold E (ps1 E ps)
def Rvt (E : Env) (ps : List SumTree) : BitVec 32 := Rfold E (ps1 E ps)
def l0L (E : Env) (r0 : Nat) : List SumTree := addRows 32 (zeros 32) r0 (E.m - r0)
def Gleft (E : Env) (r0 : Nat) (a : Levels) : BitVec 32 :=
  loopFlags E.x (zeros 32) r0 (E.m - r0) ||| combFlags E.x (l0L E r0) a ||| Gvt E (combine (l0L E r0) a)
def Rleft (E : Env) (r0 : Nat) (a : Levels) : BitVec 32 := Rvt E (combine (l0L E r0) a)

/-- Flags of `c` block iterations from block `b` with levels `a` (body rows, then promotion). -/
def blkF (E : Env) : Levels → Nat → Nat → BitVec 32
  | _, _, 0 => 0#32
  | a, b, c + 1 =>
    loopFlags E.x (zeros 32) (b * E.S) E.S ||| promFlags E.x E.lp ((b + 1) * E.S) (blkRows E b a) |||
      blkF E (promote 32 E.lp ((b + 1) * E.S) (blkRows E b a)) (b + 1) c

def lv0 : Levels := ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩

/-- Flags and result of the whole call, as the regions compute them. -/
def Gmain (E : Env) : BitVec 32 :=
  blkF E lv0 0 E.nb ||| Gleft E (E.nb * E.S) (blocks 32 E.lp lv0 0 E.nb)
def Rmain (E : Env) : BitVec 32 := Rleft E (E.nb * E.S) (blocks 32 E.lp lv0 0 E.nb)

theorem levelPower_ge (k : Nat) : 4 ≤ levelPower k := by
  simp only [levelPower]; omega

theorem S_ge (E : Env) : 16 ≤ E.S := by
  have := levelPower_ge E.m
  simp only [Env.S, Env.lp]
  calc 16 = 2 ^ 4 := rfl
    _ ≤ 2 ^ levelPower E.m := Nat.pow_le_pow_right (by decide) this

section Stages

variable {code : List (BitVec 8)} (h : RegionFacts code) {E : Env} (hv : E.Valid) (hd : Disj code E)
include h hv hd

theorem st_store (ps : List SumTree) (fa : SumTree) (f : BitVec 32) (s : State)
    (hm : MemO code E s.mem) (hs : CutStore E ps fa f s) :
    Reach (Fin E s (f ||| hsumFlags E.x ps fa ||| addFlag E (hsum ps fa))
      (add32 E.o ((hsum ps fa).eval E.x))) s :=
  seq (h.store E ps fa f) hv hd hm.1 ⟨hs, hm.2⟩ fun _ _ hm' ht =>
    seq (h.epi E _ _) hv hd hm' ht fun u hk _ hu =>
      StepReachesExt.here ⟨keep_refl E true u, hu, outIs_keep hd hk ht.out⟩

theorem st_fold (ps : List SumTree) (f : BitVec 32) (s : State) (hm : MemO code E s.mem)
    (hs : CutFold E ps f s) : Reach (Fin E s (f ||| Gfold E ps) (Rfold E ps)) s :=
  seqO (h.fold E ps f) hv hd hm hs fun t _ hm' ht => by
    by_cases hc : 4 * E.iv < E.n
    · simp only [hc, ↓reduceIte] at ht
      refine seqO (h.sveTail E _ _) hv hd hm' ⟨ht, hc⟩ fun u _ hm'' hu => ?_
      refine fin_eq (st_store h hv hd _ _ _ u hm'' hu) ?_ rfl
      simp only [Gfold, faT, BitVec.or_assoc]
    · simp only [hc, ↓reduceIte] at ht
      refine seqO (h.sideNoTail E _ _) hv hd hm' ⟨ht, by omega⟩ fun u _ hm'' hu => ?_
      have h0 : E.n - 4 * E.iv = 0 := by omega
      have hfa : faT E = .zero := by simp only [faT, h0, addSeq]
      have hsf : seqFlags E.x .zero (4 * E.iv) (E.n - 4 * E.iv) = 0#32 := by rw [h0]; rfl
      refine fin_eq (st_store h hv hd _ _ _ u hm'' hu) ?_ ?_
      · simp only [Gfold, hfa, hsf, BitVec.or_zero, BitVec.or_assoc]
      · simp only [Rfold, hfa]

theorem st_vt (ps : List SumTree) (f : BitVec 32) (s : State) (hm : MemO code E s.mem)
    (hs : if 0 < E.nT then CutVt E ps f s else CutPs E 0x52c ps f s) :
    Reach (Fin E s (f ||| Gvt E ps) (Rvt E ps)) s := by
  by_cases hc : 0 < E.nT
  · simp only [hc, ↓reduceIte] at hs
    refine seqO (h.vtLoop E ps f) hv hd hm hs fun t _ hm' ht => ?_
    refine seqO (h.vtIdx E _ _) hv hd hm' ht fun u _ hm'' hu => ?_
    refine fin_eq (st_fold h hv hd _ _ u hm'' hu) ?_ rfl
    simp only [Gvt, ps1, BitVec.or_assoc]
  · simp only [hc, ↓reduceIte] at hs
    have h0 : E.nT = 0 := by omega
    refine seqO (h.sideNoVt E ps f) hv hd hm ⟨hs, h0⟩ fun u _ hm'' hu => ?_
    have hp : ps1 E ps = ps := by simp only [ps1, h0, vecTail]
    have hf : vtFlags E.x ps (8 * E.m) E.nT = 0#32 := by rw [h0]; rfl
    refine fin_eq (st_fold h hv hd _ _ u hm'' hu) ?_ ?_
    · simp only [Gvt, hp, hf, BitVec.zero_or]
    · simp only [Rvt, hp]

theorem st_comb2 (l0 : List SumTree) (a : Levels) (f : BitVec 32) (s : State)
    (hm : MemO code E s.mem) (hs : CutComb2 E l0 a f s) :
    Reach (Fin E s (f ||| combFlags E.x l0 a ||| Gvt E (combine l0 a)) (Rvt E (combine l0 a))) s :=
  seqO (h.comb2 E l0 a f) hv hd hm hs fun t _ hm' ht => st_vt h hv hd _ _ t hm' ht

theorem st_left3 (r0 : Nat) (a : Levels) (f : BitVec 32) (s : State) (hm : MemO code E s.mem)
    (hs : CutLeft E 0x2a8 r0 a f s ∧ r0 < E.m ∧ s.regs.read 0#5 = BitVec.ofNat 64 r0) :
    Reach (Fin E s (f ||| Gleft E r0 a) (Rleft E r0 a)) s :=
  seqO (h.left3 E r0 a f) hv hd hm hs fun t _ hm' ht =>
    seqO (h.leftLoop E r0 a f) hv hd hm' ht fun u _ hm'' hu =>
      seqO (h.comb1 E r0 a _) hv hd hm'' hu fun w _ hm''' hw =>
        fin_eq (st_comb2 h hv hd _ _ _ w hm''' hw) (by simp only [Gleft, l0L, BitVec.or_assoc]) rfl

theorem st_left (r0 : Nat) (a : Levels) (f : BitVec 32) (s : State) (hm : MemO code E s.mem)
    (hs : CutLeft E 0x2a0 r0 a f s ∧ s.regs.read 0#5 = BitVec.ofNat 64 r0) :
    Reach (Fin E s (f ||| Gleft E r0 a) (Rleft E r0 a)) s :=
  seqO (h.left2 E r0 a f) hv hd hm hs fun t _ hm' ht => by
    by_cases hc : r0 < E.m
    · simp only [hc, ↓reduceIte] at ht
      exact st_left3 h hv hd r0 a f t hm' ⟨ht.1, hc, ht.2⟩
    · simp only [hc, ↓reduceIte] at ht
      have hr : r0 = E.m := by have := ht.2.2.2.1; omega
      refine seqO (h.sideNoLeft E r0 a f) hv hd hm' ⟨ht, hr⟩ fun u _ hm'' hu => ?_
      have h0 : E.m - r0 = 0 := by omega
      have hl : l0L E r0 = zeros 32 := by simp only [l0L, h0, addRows]
      have hf : loopFlags E.x (zeros 32) r0 (E.m - r0) = 0#32 := by rw [h0]; rfl
      refine fin_eq (st_comb2 h hv hd _ _ _ u hm'' hu) ?_ ?_
      · simp only [Gleft, hl, hf, BitVec.zero_or, BitVec.or_assoc]
      · simp only [Rleft, hl]

omit h hv hd in
theorem nb_succ_le {b : Nat} (hb : (b + 1) * E.S ≤ E.m) : b + 1 ≤ E.nb := by
  have hS : 0 < E.S := by unfold Env.S; exact Nat.two_pow_pos _
  exact (Nat.le_div_iff_mul_le hS).2 hb

omit h hv hd in
theorem nb_lt {b : Nat} (hb : E.m < (b + 1) * E.S) : E.nb < b + 1 := by
  have hS : 0 < E.S := by unfold Env.S; exact Nat.two_pow_pos _
  exact (Nat.div_lt_iff_lt_mul hS).2 hb

theorem st_blocks : ∀ (c b : Nat) (a : Levels) (f : BitVec 32) (s : State), c = E.nb - b →
    MemO code E s.mem → CutBlk E b a f s →
    Reach (Fin E s (f ||| blkF E a b c ||| Gleft E (E.nb * E.S) (blocks 32 E.lp a b c))
      (Rleft E (E.nb * E.S) (blocks 32 E.lp a b c))) s := by
  intro c
  induction c with
  | zero =>
    intro b a f s hc _ hs
    have := nb_succ_le hs.2.2.2.2.2.1
    omega
  | succ c ih =>
    intro b a f s hc hm hs
    refine seqO (h.blkEntry E b a f) hv hd hm hs fun t1 _ hm1 h1 => ?_
    refine seqO (h.body E b a f) hv hd hm1 h1 fun t2 _ hm2 h2 => ?_
    refine seqO (h.reload E b a _) hv hd hm2 h2 fun t3 _ hm3 h3 => ?_
    refine seqO (h.prom E b a _) hv hd hm3 h3 fun t4 _ hm4 h4 => ?_
    refine seqO (h.blkCount E b _ _) hv hd hm4 h4 fun t5 _ hm5 h5 => ?_
    by_cases hb : (b + 2) * E.S ≤ E.m
    · simp only [hb, ↓reduceIte] at h5
      have hc' : c = E.nb - (b + 1) := by omega
      refine fin_eq (ih (b + 1) _ _ t5 hc' hm5 h5) ?_ rfl
      simp only [blkF, BitVec.or_assoc]
      rfl
    · simp only [hb, ↓reduceIte] at h5
      have hnb : E.nb = b + 1 := by
        have h1' := nb_succ_le hs.2.2.2.2.2.1
        have h3' : E.m < (b + 2) * E.S := by omega
        have h2' := nb_lt (b := b + 1) h3'
        omega
      have hc0 : c = 0 := by omega
      subst hc0
      refine seqO (h.left1 E (b + 1) _ _) hv hd hm5 h5 fun t6 _ hm6 h6 => ?_
      refine fin_eq (st_left h hv hd _ _ _ t6 hm6 h6) ?_ ?_
      · simp only [blkF, blocks, hnb, BitVec.or_zero, BitVec.or_assoc]; rfl
      · simp only [blocks, hnb]; rfl

theorem st_lp (s : State) (hm : MemO code E s.mem) (hs : CutLp E s ∧ 95 < E.n) :
    Reach (Fin E s (0#32 ||| Gmain E) (Rmain E)) s :=
  seqO (h.pro3 E) hv hd hm hs fun t _ hm' ht => by
    by_cases hc : E.m < E.S
    · simp only [hc, ↓reduceIte] at ht
      refine seqO (h.sideNoBlk E) hv hd hm' ⟨ht.1, ht.2, hs.2, hc⟩ fun u _ hm'' hu => ?_
      have hm3 : 0 < E.m := by simp only [Env.m]; omega
      have hnb : E.nb = 0 := Nat.div_eq_of_lt hc
      refine fin_eq (st_left3 h hv hd 0 lv0 0#32 u hm'' ⟨hu.1, hm3, hu.2⟩) ?_ ?_
      · simp only [Gmain, hnb, blkF, blocks, Nat.zero_mul, BitVec.zero_or]
      · simp only [Rmain, hnb, blocks, Nat.zero_mul]
    · simp only [hc, ↓reduceIte] at ht
      refine fin_eq (st_blocks h hv hd E.nb 0 lv0 0#32 t (by omega) hm' ht) ?_ rfl
      simp only [Gmain, BitVec.or_assoc]

/-- **Composition of all regions**, from the function entry. -/
theorem core (s : State) (hm : MemO code E s.mem) (hs : CutEntry E s) :
    Reach (Fin E s (0#32 ||| Gmain E) (Rmain E)) s :=
  seqO (h.pro1 E) hv hd hm hs fun t _ hm' ht => by
    by_cases h95 : E.n ≤ 95
    · simp only [h95, ↓reduceIte] at ht
      refine seqO (h.sideSmallN E) hv hd hm' ⟨ht.1, ht.2, h95⟩ fun u _ hm'' hu => ?_
      have hnb : E.nb = 0 := by
        have := S_ge E
        exact Nat.div_eq_of_lt (by simp only [Env.m]; omega)
      refine fin_eq (st_left h hv hd 0 lv0 0#32 u hm'' ⟨hu.1, by simpa using hu.2⟩) ?_ ?_
      · simp only [Gmain, hnb, blkF, blocks, Nat.zero_mul, BitVec.zero_or]
      · simp only [Rmain, hnb, blocks, Nat.zero_mul]
    · simp only [h95, ↓reduceIte] at ht
      by_cases hl : ceilLog2 E.m ≤ 19
      · simp only [hl, ↓reduceIte] at ht
        exact seqO (h.sideLp E) hv hd hm' ⟨ht.1, ht.2, by omega, hl⟩ fun u _ hm'' hu =>
          st_lp h hv hd u hm'' ⟨hu, by omega⟩
      · simp only [hl, ↓reduceIte] at ht
        exact seqO (h.pro2 E) hv hd hm' ⟨ht.1, ht.2.1, by omega, by omega, ht.2.2⟩ fun u _ hm'' hu =>
          st_lp h hv hd u hm'' ⟨hu, by omega⟩

end Stages

end FPLean.Spikes.Integration
