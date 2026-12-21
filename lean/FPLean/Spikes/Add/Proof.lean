import FPLean.Spikes.Add.Spec

/-! Proof of `AddT1` (statement in `FPLean.Spikes.Add.Spec`). -/

set_option autoImplicit false
set_option Elab.async false

namespace FPLean.Spikes.Add

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink

theorem add_T1 : AddT1 := by
  intro onExit pl a b
  sym_open_inv as ⟨ha, hb⟩
  sym_block
  sym_ret
  subst ha hb
  exact ⟨rfl, rfl⟩

end FPLean.Spikes.Add
