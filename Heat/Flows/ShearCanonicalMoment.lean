module

public import Heat.Flows.ShearCanonicalMixed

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

set_option maxHeartbeats 1700000 in
lemma tangent :
    32*P.d^2 = Obstruction.tangent s P.z P.a P.y := by
  have he := h.toLaws.transverse
  have hr := h.hr
  have hu := h.U
  rw [h.ha,h.delta,h.α,h.r,h.v,h.hz',h.eg,h.toLaws.bs,Model.M,h.α,Model.L,
    h.g,h.j] at he
  rw [h.ha,h.hj,h.hz',h.hs,h.α,h.g,h.r,h.v,h.j] at hr
  rw [Obstruction.shape,Model.y,h.j] at hu
  rw [Obstruction.tangent,Model.y,h.j]
  linear_combination 16*he+hr+(2*P.a-(1-s+ -1-2*(-3+2*s)+2*P.a)+2*P.a)*hu

end Leading

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
