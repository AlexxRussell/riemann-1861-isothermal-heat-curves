module

public import Heat.Flows.ShearNormalizeLeading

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


namespace Exceptional
namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

/-- No exceptional shear can carry four basic Laplace iterates
of a function independent of its first Laplacian. -/
theorem exclusion {U : Space K} {A : Triad K} (c : Coordinates U A S) (k : Scales U A S)
    {y : K} (ht : ∀ i : ℕ, S.T (U.lap^[i] y) = 0)
    (hi : S.R y*S.D (U.lap y) ≠ S.R (U.lap y)*S.D y) : False :=
  h.impossible (h.snapshot c k (ht 0) (ht 1) (ht 2))
    (h.snapshot c k (ht 1) (ht 2) (ht 3))
    (h.snapshot c k (ht 2) (ht 3) (ht 4)) hi

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
