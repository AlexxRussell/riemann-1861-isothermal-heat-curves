module

public import Heat.Flows.ShearCanonicalCurrent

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

set_option maxHeartbeats 1500000 in
lemma shape_eq : Obstruction.F s P.z P.a P.y = 0 := by
  have he := h.toLaws.eliminate
  rw [Model.L,h.g] at he
  have hi : (8*(3*(s-1)/4-P.z-P.a^2))*Obstruction.tangent s P.z P.a P.y-
      (Obstruction.shape s P.z P.a P.y)^2 = 0 := by
    rw [←h.tangent,←h.U]
    linear_combination 256*he
  unfold Obstruction.tangent Obstruction.shape at hi
  unfold Obstruction.F Obstruction.f00 Obstruction.f10 Obstruction.f20 Obstruction.f30
    Obstruction.f01 Obstruction.f11 Obstruction.f21 Obstruction.f02
  linear_combination hi

end Leading

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
