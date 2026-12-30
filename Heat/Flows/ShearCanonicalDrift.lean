module

public import Heat.Flows.ShearGeometryNorm
public import Heat.Flows.ShearObstructionImpossible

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
/-- Transverse variable with the prescribed trace subtracted. -/
def Model.y (P : Model K) := 2*P.c-6*P.z+P.j

namespace Leading
variable {P : Model K} {s : K} [CharZero K] (h : Leading P s)
include h

omit [CharZero K] in
lemma delta : P.δ = -1 := by rw [Model.δ,h.r,h.v]; ring

lemma kappa : P.κ = 3/2 := by
  have h₃ : P.E 3 = 0 := by simpa using P.E.map_natCast 3
  rw [Model.κ,h.v,h.α,map_add,map_neg,h₃,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,d_two,h.es]
  ring

omit [CharZero K] in
lemma hz' : P.H P.z = -(1+2*P.a)*P.z := by rw [h.hz,h.delta]; ring

lemma gap : Obstruction.gap s P.z = 4*P.L := by
  rw [Obstruction.gap,Model.L,h.g]
  ring

lemma hg : P.H P.g = 3*s*(1-s)/4 := by
  have h₃ : P.H 3 = 0 := by simpa using P.H.map_natCast 3
  rw [h.g,Derivation.leibniz_div_const _ _ _ (d_four _),smul_eq_mul,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,h₃,map_sub,P.H.map_one_eq_zero,h.hs]
  ring

lemma eg : P.E P.g = 3*s/4 := by
  have h₃ : P.E 3 = 0 := by simpa using P.E.map_natCast 3
  rw [h.g,Derivation.leibniz_div_const _ _ _ (d_four _),smul_eq_mul,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,h₃,map_sub,P.E.map_one_eq_zero,h.es]
  ring

end Leading

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
