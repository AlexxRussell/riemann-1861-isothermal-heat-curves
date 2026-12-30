module

public import Heat.Flows.ShearCanonicalReduction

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

namespace Geometry
namespace Leading
variable {P : Model K} {s : K} [CharZero K] (h : Leading P s)
include h

/-- The two Euler directions suffice to rule out the nonminimal model. -/
theorem exclude : False :=
  h.field.impossible P.E P.T h.es h.ts h.nz h.changing h.gap_ne h.shear_ne h.shape_eq

end Leading

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
