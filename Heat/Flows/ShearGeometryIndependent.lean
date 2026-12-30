module

public import Heat.Flows.ShearGeometryShape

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
namespace Laws
variable {P : Model K} [CharZero K] (h : Laws P)
include h

lemma mixed :
    P.z*(P.a*P.E P.a+P.b*P.T P.a) =
    P.z*(P.E P.g/2-P.c)-P.M*P.b^2+2*P.a*P.U := by
  rw [←h.U]
  linear_combination P.z*h.et-P.b*h.second

lemma angular :
    P.L*P.z*P.E P.a =
    P.a*P.z*(P.E P.g/2-P.c)+P.κ*P.z*P.b^2+(2*P.L+P.z)*P.U := by
  rw [←h.shape,←h.U]
  linear_combination P.a*P.z*h.et+P.b^2*h.first-P.a*P.b*h.second-P.b*P.z*h.tt

lemma tangential :
    P.L*P.H P.c =
    -(P.a*P.z*(P.E P.g/2-P.c)+P.κ*P.z*P.b^2+(2*P.L+P.z)*P.U)+
      P.L*((P.δ-2*P.a-P.v)*P.c-P.α*P.H P.z/2-2*P.U) := by
  rw [h.hc,mul_assoc 2 P.b,h.U]
  linear_combination -h.angular

end Laws

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
