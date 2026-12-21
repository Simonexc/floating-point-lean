import FPLean.Trusted.Proofs.ISAExt

/-!
# The extension only replaces behaviour where AlphaProof's model stops (untrusted, proved)

On every word that `decodeExt` claims, AlphaProof's own `Step` cannot continue running:
`FADDA .S` words do not decode (`Step.halt_unmapped`, status `.Halted`), and `FADD .4S` words decode
to `simdThreeSame` whose evaluation sets status `.Exception`. So `StepExt` differs from `Step` only
on transitions where AlphaProof's model has already given up (`base_step_not_running`): any theorem
proved about a run that never reaches such a word means the same under either relation, and the
extension cannot make a previously "running" AlphaProof behaviour disappear.

The two decoder facts are checked by kernel evaluation over all 8192 resp. 32768 claimed words
(`decide +kernel`: checked by the kernel, no compiled-code trust).
-/

set_option autoImplicit false

namespace FPLean.Trusted

open AsmCore Arm64

/-- AlphaProof's decoder rejects every `FADDA .S` word. -/
theorem decode_encFaddaS : ∀ pg : BitVec 3, ∀ zm vdn : BitVec 5,
    decode (encFaddaS pg zm vdn) = none := by
  decide +kernel

/-- `decode_encFaddV4S` for a fixed `Rd` (split per `Rd` to bound kernel time and memory). -/
private def DecFaddV4SAt (k : Nat) : Prop :=
  ∀ rm rn : BitVec 5, decode (encFaddV4S rm rn (BitVec.ofNat 5 k)) =
    some (.simdThreeSame true false 0#2 rm 0x1a#5 rn (BitVec.ofNat 5 k))

private theorem decFaddV4S_0 : DecFaddV4SAt 0 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_1 : DecFaddV4SAt 1 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_2 : DecFaddV4SAt 2 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_3 : DecFaddV4SAt 3 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_4 : DecFaddV4SAt 4 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_5 : DecFaddV4SAt 5 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_6 : DecFaddV4SAt 6 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_7 : DecFaddV4SAt 7 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_8 : DecFaddV4SAt 8 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_9 : DecFaddV4SAt 9 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_10 : DecFaddV4SAt 10 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_11 : DecFaddV4SAt 11 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_12 : DecFaddV4SAt 12 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_13 : DecFaddV4SAt 13 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_14 : DecFaddV4SAt 14 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_15 : DecFaddV4SAt 15 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_16 : DecFaddV4SAt 16 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_17 : DecFaddV4SAt 17 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_18 : DecFaddV4SAt 18 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_19 : DecFaddV4SAt 19 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_20 : DecFaddV4SAt 20 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_21 : DecFaddV4SAt 21 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_22 : DecFaddV4SAt 22 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_23 : DecFaddV4SAt 23 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_24 : DecFaddV4SAt 24 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_25 : DecFaddV4SAt 25 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_26 : DecFaddV4SAt 26 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_27 : DecFaddV4SAt 27 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_28 : DecFaddV4SAt 28 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_29 : DecFaddV4SAt 29 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_30 : DecFaddV4SAt 30 := by unfold DecFaddV4SAt; decide +kernel
private theorem decFaddV4S_31 : DecFaddV4SAt 31 := by unfold DecFaddV4SAt; decide +kernel

/-- AlphaProof decodes every `FADD .4S` word to `simdThreeSame` with `Q = 1`, `U = 0`, `size = 0`,
    opcode `0b11010`, and the same registers. -/
theorem decode_encFaddV4S (rm rn rd : BitVec 5) :
    decode (encFaddV4S rm rn rd) = some (.simdThreeSame true false 0#2 rm 0x1a#5 rn rd) := by
  have hrd : rd = BitVec.ofNat 5 rd.toNat := by simp
  have hlt : rd.toNat < 32 := rd.isLt
  have key : ∀ k, k < 32 → DecFaddV4SAt k := by
    intro k hk
    match k, hk with
    | 0, _ => exact decFaddV4S_0
    | 1, _ => exact decFaddV4S_1
    | 2, _ => exact decFaddV4S_2
    | 3, _ => exact decFaddV4S_3
    | 4, _ => exact decFaddV4S_4
    | 5, _ => exact decFaddV4S_5
    | 6, _ => exact decFaddV4S_6
    | 7, _ => exact decFaddV4S_7
    | 8, _ => exact decFaddV4S_8
    | 9, _ => exact decFaddV4S_9
    | 10, _ => exact decFaddV4S_10
    | 11, _ => exact decFaddV4S_11
    | 12, _ => exact decFaddV4S_12
    | 13, _ => exact decFaddV4S_13
    | 14, _ => exact decFaddV4S_14
    | 15, _ => exact decFaddV4S_15
    | 16, _ => exact decFaddV4S_16
    | 17, _ => exact decFaddV4S_17
    | 18, _ => exact decFaddV4S_18
    | 19, _ => exact decFaddV4S_19
    | 20, _ => exact decFaddV4S_20
    | 21, _ => exact decFaddV4S_21
    | 22, _ => exact decFaddV4S_22
    | 23, _ => exact decFaddV4S_23
    | 24, _ => exact decFaddV4S_24
    | 25, _ => exact decFaddV4S_25
    | 26, _ => exact decFaddV4S_26
    | 27, _ => exact decFaddV4S_27
    | 28, _ => exact decFaddV4S_28
    | 29, _ => exact decFaddV4S_29
    | 30, _ => exact decFaddV4S_30
    | 31, _ => exact decFaddV4S_31
    | _ + 32, h => exact absurd h (by omega)
  rw [hrd]
  exact key _ hlt rm rn

/-- AlphaProof's evaluation of that `simdThreeSame` instruction always raises `.Exception`. -/
theorem execInstPure_faddV4S_exception {OsExt VmExt : Type} [VmMeta VmExt] (rm rn rd : BitVec 5)
    (s : CpuState OsExt VmExt) :
    ∃ msg, (execInstPure (.simdThreeSame true false 0#2 rm 0x1a#5 rn rd) s).status =
      .Exception msg := by
  simp [execInstPure, evalSimdThreeSameExt, applySimdSatResult, simdThreeSameFpMnemonic]

/-- On a claimed word, every AlphaProof `Step` leads to a non-running state (`.Halted` for
    `FADDA`, `.Exception` for vector `FADD`). -/
theorem base_step_not_running {OsExt VmExt : Type} [VmMeta VmExt] {prog : CpuProgram OsExt VmExt}
    {s s' : CpuState OsExt VmExt} {w : BitVec 32} {i : ExtInstr}
    (hfetch : fetchWord s.mem s.pc = some w) (hdec : decodeExt w = some i)
    (h : Step prog s s') : s'.status ≠ .Running := by
  have hfm : prog.fetchMem s.mem s.pc = decode w := by
    rw [fetchMem_eq_bind, hfetch]; rfl
  cases i with
  | faddaS pg zm vdn =>
    have hw := (decodeExt_eq_some_faddaS_iff w pg zm vdn).1 hdec
    have hnone : prog.fetchMem s.mem s.pc = none := by rw [hfm, hw, decode_encFaddaS]
    cases h with
    | exec _ hf _ => rw [hnone] at hf; cases hf
    | exec_svc _ hf _ => rw [hnone] at hf; cases hf
    | halt_unmapped _ _ => simp
  | faddV4S rm rn rd =>
    have hw := (decodeExt_eq_some_faddV4S_iff w rm rn rd).1 hdec
    have hsome : prog.fetchMem s.mem s.pc = some (.simdThreeSame true false 0#2 rm 0x1a#5 rn rd) := by
      rw [hfm, hw, decode_encFaddV4S]
    cases h with
    | exec _ hf _ =>
      rw [hsome] at hf
      cases hf
      obtain ⟨msg, hmsg⟩ := execInstPure_faddV4S_exception (VmExt := VmExt) rm rn rd s
      rw [hmsg]
      simp
    | exec_svc _ hf _ => rw [hsome] at hf; cases hf
    | halt_unmapped _ hf => rw [hsome] at hf; cases hf

end FPLean.Trusted
