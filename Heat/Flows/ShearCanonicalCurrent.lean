module

public import Heat.Flows.ShearCanonicalMoment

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

set_option maxHeartbeats 1800000 in
lemma slope : 16*P.L*P.H P.y = Obstruction.slope s P.z P.a P.y := by
  have hi := h.toLaws.tangential
  have hu := h.U
  rw [h.eg,h.kappa,h.toLaws.bs,h.delta,h.v,h.α,h.hz',Model.L,h.g] at hi
  rw [Obstruction.shape,Model.y,h.j] at hu
  have h₆ : P.H 6 = 0 := Obstruction.numeral _ _
  rw [Model.y,map_add,map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_two,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,h₆,h.hj,h.hz',Model.L,h.g,
    Obstruction.slope,h.j]
  linear_combination 32*hi-2*(4*(3*(s-1)/4-P.z)+P.z)*hu

end Leading

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
