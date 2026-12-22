-- STATUS: APPROVED (CP1, reports/decisions/2026-12-22-checkpoint1.md)
import FPLean.Kernels.TorchSum.SpecV2
import FPLean.Kernels.TorchSum.Schedule

/-!
# Contract v2: the schedule certificate (statement)

The **certificate** a schedule model must satisfy against the frozen contract v2: every input is read
exactly once, and the addition depth is within the spec's fixed budget `V2.refDepthD`. It is a
statement about the schedule model, so it lives in this STATUS-headed, hashed file
(`ci/statements.sha256`) rather than in the proof file. Moved here unchanged from
`Proofs/ContractV2.lean` (round-2 review item S6); its proof is `scheduleCertifiesV2_neonWheel`
there.
-/

set_option autoImplicit false

namespace FPLean.TorchSum

/-- **Certificate** of a schedule against the frozen contract: every input read exactly once, and
the addition depth within `V2.refDepthD`. -/
def ScheduleCertifiesV2 (v : Variant) : Prop :=
  (∀ n : ℕ, (schedule v n).leaves.Perm (List.range n)) ∧
    ∀ n : ℕ, (schedule v n).depth ≤ V2.refDepthD n

end FPLean.TorchSum
