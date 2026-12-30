module

public import Heat.Flows.ShearTransferPatch

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal

open Heat.Helmholtz.Null

theorem real_symmetry {o : Point} {P : Patch (Frac o)} {y : Frac o} (hr : P.Regular)
    (hz : P.frame.B ≠ 0) (ht : ∀ i : ℕ, P.T (P.P.lap^[i] y) = 0)
    (hdet : P.R y*P.D (P.P.lap y) ≠ P.R (P.P.lap y)*P.D y) : Symmetry P :=
  symmetry hr (Proportion.real o) hz ht hdet

end Shear
end Moving
end Heat.Flows
