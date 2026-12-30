module

public import Heat.Flows.ShearTransferLift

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

/-- A nonnormal orthogonal chart carrying a cyclic heat witness has a
constant Cartesian translation preserving the common level curves. -/
theorem symmetry [CharZero K] {P : Patch K} {y : K} (hr : P.Regular)
    (hi : Proportion.FiveSquares K) (hz : P.frame.B ≠ 0)
    (ht : ∀ i : ℕ, P.T (P.P.lap^[i] y) = 0)
    (hdet : P.R y*P.D (P.P.lap y) ≠ P.R (P.P.lap y)*P.D y) : Symmetry P := by
  let p : Jets P.P P.frame y (P.P.lap y) := ⟨ht 0,ht 1,ht 2,ht 1,ht 2,ht 3,hdet⟩
  rcases Proportion.dichotomy hr hi hz p with he|h
  · obtain ⟨L,f,z,W,M,u,hu⟩ := Extension.adjoin P.P P.H⁻¹
    have h := M.regular hr
    apply False.elim
    apply (M.exceptional hr hu hz he).exclusion (U := W) h.coordinates h.scales (M.iterates ht)
    rw [M.lap]
    exact (M.jets p).independent
  exact h

end Shear
end Moving
end Heat.Flows
