module

public import Heat.Flows.ShearCanonicalDrift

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

lemma hj : P.H P.j = 15*s*(1-s)/4-2*s^2*(1-s) := by
  have h₃ : P.H 3 = 0 := by simpa using P.H.map_natCast 3
  have h₁₅ : P.H 15 = 0 := by simpa using P.H.map_natCast 15
  rw [h.j,map_sub,map_add,map_neg,h₃,Derivation.leibniz_div_const _ _ _ (d_four _),
    smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h₁₅,d_sq,h.hs]
  ring

lemma normal : 2*P.H P.a = Obstruction.normal s P.z P.a P.y := by
  rw [h.ha,Obstruction.normal,Model.y,h.α,h.g,h.r,h.v]
  ring

lemma U : 16*P.U = Obstruction.shape s P.z P.a P.y := by
  rw [Model.U,Model.R,h.hg,h.delta,h.r,h.v,Model.L,h.α,h.g,h.j,
    Obstruction.shape,Model.y,h.j]
  ring

end Leading

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
