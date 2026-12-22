-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Integration.Judgment
import FPLean.Spikes.Integration.Outer

/-!
# Integration skeleton: the headline with the five proved block-loop fields discharged (untrusted, proved)

`RegionFactsOpen code` is `RegionFacts code` without `blkEntry`, `body`, `reload`, `prom` and
`blkCount`, which are proved (`Outer.lean`, `Shape.lean`) from the code words `OuterWords code`.
`skeleton_open` is the headline with only the 21 open region facts, the code words and `ModelFacts`
as hypotheses.
-/

set_option autoImplicit false

namespace FPLean.Spikes.Integration

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade

/-- The region hypotheses still open after the spike (21 of 26 fields of `RegionFacts`). -/
structure RegionFactsOpen (code : List (BitVec 8)) : Prop where
  /-- `0x000–0x0ac`: frame push, saves, `⌊n/4⌋`, `⌊n/32⌋` and the other constants; three exits. -/
  pro1 : ∀ E, Region code E false (CutEntry E) fun t =>
    if E.n ≤ 95 then t.pc = E.pcOf 0x4a8 ∧ Mid E false 0#32 t
    else if ceilLog2 E.m ≤ 19 then t.pc = E.pcOf 0x510 ∧ Mid E true 0#32 t
    else t.pc = E.pcOf 0x0b0 ∧ Mid E true 0#32 t ∧ t.regs.read 0#5 = BitVec.ofNat 64 (ceilLog2 E.m)
  /-- `0x0b0–0x0c4`: `lp = ⌊CeilLog2 m / 4⌋` (large `lp`). -/
  pro2 : ∀ E, Region code E false
    (fun s => s.pc = E.pcOf 0x0b0 ∧ Mid E true 0#32 s ∧ 95 < E.n ∧ 19 < ceilLog2 E.m ∧
      s.regs.read 0#5 = BitVec.ofNat 64 (ceilLog2 E.m))
    (CutLp E)
  /-- `0x510–0x520`: `lp = 4` (side path). -/
  sideLp : ∀ E, Region code E false
    (fun s => s.pc = E.pcOf 0x510 ∧ Mid E true 0#32 s ∧ 95 < E.n ∧ ceilLog2 E.m ≤ 19) (CutLp E)
  /-- `0x0c8–0x14c`: no full block (`m < 2^lp`), or masks, block pointers and L1–L3 zeroed. -/
  pro3 : ∀ E, Region code E false (fun s => CutLp E s ∧ 95 < E.n) fun t =>
    if E.m < E.S then t.pc = E.pcOf 0x558 ∧ Mid E true 0#32 t
    else CutBlk E 0 ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩ 0#32 t
  /-- `0x290–0x29c`: L3 swap (`v10`/`v28`), `x21` reloaded. -/
  left1 : ∀ E b a f, Region code E false (CutBlkDone E b a f)
    (fun t => CutLeft E 0x2a0 (b * E.S) a f t ∧ t.regs.read 0#5 = BitVec.ofNat 64 (b * E.S))
  /-- `0x2a0–0x2a4`: leftover rows or not. -/
  left2 : ∀ E r0 a f, Region code E false
    (fun s => CutLeft E 0x2a0 r0 a f s ∧ s.regs.read 0#5 = BitVec.ofNat 64 r0) fun t =>
    if r0 < E.m then CutLeft E 0x2a8 r0 a f t ∧ t.regs.read 0#5 = BitVec.ofNat 64 r0
    else CutLeft E 0x534 r0 a f t
  /-- `0x2a8–0x2d4`: leftover-loop setup (spills, L0 zeroed). -/
  left3 : ∀ E r0 a f, Region code E false
    (fun s => CutLeft E 0x2a8 r0 a f s ∧ r0 < E.m ∧ s.regs.read 0#5 = BitVec.ofNat 64 r0)
    (CutLeftLoop E r0 a f)
  /-- `0x2d8–0x318`: the leftover loop, rows `r0 … m-1`. -/
  leftLoop : ∀ E r0 a f, Region code E false (CutLeftLoop E r0 a f)
    (CutComb1 E r0 a (f ||| loopFlags E.x (zeros 32) r0 (E.m - r0)))
  /-- `0x31c–0x320`: reload of `V11, V21, V22, V28`. -/
  comb1 : ∀ E r0 a f, Region code E false (CutComb1 E r0 a f)
    (CutComb2 E (addRows 32 (zeros 32) r0 (E.m - r0)) a f)
  /-- `0x534–0x554`: no leftover row (L0 zeroed). -/
  sideNoLeft : ∀ E r0 a f, Region code E false
    (fun s => CutLeft E 0x534 r0 a f s ∧ r0 = E.m) (CutComb2 E (zeros 32) a f)
  /-- `0x324–0x394`: final combine; vector-tail steps or not. -/
  comb2 : ∀ E l0 a f, Region code E false (CutComb2 E l0 a f) fun t =>
    if 0 < E.nT then CutVt E (combine l0 a) (f ||| combFlags E.x l0 a) t
    else CutPs E 0x52c (combine l0 a) (f ||| combFlags E.x l0 a) t
  /-- `0x398–0x3ac`: the 2-vector loop (`nT` steps). -/
  vtLoop : ∀ E ps f, Region code E false (CutVt E ps f)
    (CutPs E 0x3b0 (vecTail .neonWheel ps (8 * E.m) E.nT) (f ||| vtFlags E.x ps (8 * E.m) E.nT))
  /-- `0x3b0`: `x0 = x12`. -/
  vtIdx : ∀ E ps f, Region code E false (CutPs E 0x3b0 ps f) (CutFold E ps f)
  /-- `0x52c–0x530`: no vector-tail step, `x0 = x18`. -/
  sideNoVt : ∀ E ps f, Region code E false (fun s => CutPs E 0x52c ps f s ∧ E.nT = 0)
    (CutFold E ps f)
  /-- `0x3b4–0x3d4`: accumulator fold; scalar elements left or not. -/
  fold : ∀ E ps f, Region code E false (CutFold E ps f) fun t =>
    if 4 * E.iv < E.n then CutTail E 0x3d8 (foldAcc .neonWheel ps) (f ||| foldFlags3 E.x ps) t
    else CutTail E 0x524 (foldAcc .neonWheel ps) (f ||| foldFlags3 E.x ps) t
  /-- `0x3d8–0x408`: the SVE scalar tail. -/
  sveTail : ∀ E ps f, Region code E false (fun s => CutTail E 0x3d8 ps f s ∧ 4 * E.iv < E.n)
    (CutStore E ps (addSeq .zero (4 * E.iv) (E.n - 4 * E.iv))
      (f ||| seqFlags E.x .zero (4 * E.iv) (E.n - 4 * E.iv)))
  /-- `0x524–0x528`: no scalar tail (`S2 = +0`). -/
  sideNoTail : ∀ E ps f, Region code E false (fun s => CutTail E 0x524 ps f s ∧ E.n ≤ 4 * E.iv)
    (CutStore E ps .zero f)
  /-- `0x40c–0x464`: horizontal reduce, `*out ⊕ inner`, store (`x4 = 1`: no further row). -/
  store : ∀ E ps fa f, Region code E true (CutStore E ps fa f)
    (CutEpi E (add32 E.o ((hsum ps fa).eval E.x))
      (f ||| hsumFlags E.x ps fa ||| (fpAdd fpFormat32 .RNE E.o ((hsum ps fa).eval E.x)).2))
  /-- `0x468–0x480`: restores, frame pop, `ret`. -/
  epi : ∀ E r f, Region code E false (CutEpi E r f) (CutRet E f)
  /-- `0x4a8–0x50c`: `n < 96` (all levels zero, `x0 = 0`). -/
  sideSmallN : ∀ E, Region code E false (fun s => s.pc = E.pcOf 0x4a8 ∧ Mid E false 0#32 s ∧ E.n ≤ 95)
    (fun t => CutLeft E 0x2a0 0 ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩ 0#32 t ∧
      t.regs.read 0#5 = 0#64)
  /-- `0x558–0x5c0`: no full block (`m < 2^lp`; levels zero, `x0 = 0`, `x21` reloaded). -/
  sideNoBlk : ∀ E, Region code E false
    (fun s => s.pc = E.pcOf 0x558 ∧ Mid E true 0#32 s ∧ 95 < E.n ∧ E.m < E.S)
    (fun t => CutLeft E 0x2a8 0 ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩ 0#32 t ∧
      t.regs.read 0#5 = 0#64)

theorem regionFacts_of {code : List (BitVec 8)} (h : RegionFactsOpen code) (hw : OuterWords code) :
    RegionFacts code where
    pro1 := h.pro1
    pro2 := h.pro2
    sideLp := h.sideLp
    pro3 := h.pro3
    blkEntry := entry_field hw.entry
    body := body_field hw.body
    reload := reload_field hw.reload
    prom := prom_field hw.prom hw.zl1
    blkCount := count_field hw.count
    left1 := h.left1
    left2 := h.left2
    left3 := h.left3
    leftLoop := h.leftLoop
    comb1 := h.comb1
    sideNoLeft := h.sideNoLeft
    comb2 := h.comb2
    vtLoop := h.vtLoop
    vtIdx := h.vtIdx
    sideNoVt := h.sideNoVt
    fold := h.fold
    sveTail := h.sveTail
    sideNoTail := h.sideNoTail
    store := h.store
    epi := h.epi
    sideSmallN := h.sideSmallN
    sideNoBlk := h.sideNoBlk

/-- **The integration skeleton, block loop discharged.** -/
theorem skeleton_open (code : List (BitVec 8)) (h : RegionFactsOpen code) (hw : OuterWords code)
    (hM : ModelFacts) : VisT1V2_SVE128 code :=
  skeleton code (regionFacts_of h hw) hM

end FPLean.Spikes.Integration
