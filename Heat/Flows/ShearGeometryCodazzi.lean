module

public import Heat.Flows.ShearGeometryModel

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
structure Laws (P : Model K) : Prop where
  nz : P.z ≠ 0
  changing : P.T P.z ≠ 0
  tg : P.T P.g = 0
  shape : P.a^2+P.b^2 = P.L
  hz : P.H P.z = (P.δ-2*P.a)*P.z
  ha : P.H P.a = 2*P.a^2-2*P.g+(3-2*P.α)*P.z+(P.r-P.v)*P.a+P.j+2*P.c
  hb : P.H P.b = (P.r-P.v+2*P.a)*P.b+2*P.d
  he : ∀ y, P.H (P.E y) = P.E (P.H y)-P.α*P.H y-P.v*P.E y-2*P.b*P.T y
  ht : ∀ y, P.H (P.T y) = P.T (P.H y)+(2*P.a-P.v)*P.T y
  ed : P.E P.δ = 0
  td : P.T P.δ = 0
  first : P.z*(P.E P.a+P.T P.b) = P.M*P.a+2*P.b*P.d+P.z*P.κ
  second : P.z*(P.E P.b-P.T P.a) = P.M*P.b-2*P.a*P.d

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
