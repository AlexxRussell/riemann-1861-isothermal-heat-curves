module

public import Heat.Flows.ShearGeometryEliminate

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
/-- The exceptional case with minimal level surfaces. -/
structure Minimal (P : Model K) : Prop extends Laws P where
  α : P.α = 2
  r : P.r = 0
  v : P.v = 0
  j : P.j = -P.g
  hg : P.H P.g = 0

/-- The exceptional case with nonzero leading coefficient. -/
structure Leading (P : Model K) (s : K) : Prop extends Laws P where
  α : P.α = 3
  r : P.r = 1-s
  v : P.v = -3+2*s
  g : P.g = 3*(s-1)/4
  j : P.j = -3+15*s/4-s^2
  hs : P.H s = s*(1-s)
  es : P.E s = s
  ts : P.T s = 0

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
