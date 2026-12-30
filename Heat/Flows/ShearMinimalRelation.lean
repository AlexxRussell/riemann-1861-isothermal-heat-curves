module

public import Heat.Flows.ShearMinimalTangent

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
namespace Minimal
variable {P : Model K} [CharZero K] (h : Minimal P)
include h

lemma hr :
    P.H P.R = (P.H P.a*(P.g+4*P.z)+4*P.a*P.H P.z)/2 := by
  rw [h.R,Moving.half,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,
    h.hg,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_four]
  ring

set_option maxHeartbeats 500000 in
lemma norm : 4*P.d^2 = P.energy-P.w^2 := by
  have hi := h.toLaws.transverse
  rw [h.hr,h.ha',h.delta,h.r,h.α,h.v,h.hz',h.U,h.toLaws.bs,
    Model.M,h.α,h.j,Model.L,Model.w] at hi
  rw [Model.energy,Model.rate,Model.w]
  linear_combination 2*hi

end Minimal

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
