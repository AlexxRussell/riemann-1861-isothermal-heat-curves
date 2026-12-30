module

public import Heat.Flows.ShearGeometryCodazzi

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

lemma dn : P.d ≠ 0 := by
  intro hd
  exact h.changing (by rw [P.tz,hd,mul_zero])

lemma bn : P.b ≠ 0 := by
  intro he
  have hi := h.hb
  rw [he,map_zero,mul_zero,zero_add] at hi
  exact h.dn ((mul_eq_zero.mp hi.symm).resolve_left two_ne_zero)

omit [CharZero K] in
lemma ln : P.L ≠ 0 := by
  intro he
  have hi := congrArg P.T he
  rw [Model.L,map_sub,h.tg,map_zero,zero_sub,neg_eq_zero] at hi
  exact h.changing hi

lemma hc :
    P.H P.c = -P.z*P.E P.a+(P.δ-2*P.a-P.v)*P.c-P.α*P.H P.z/2-2*P.b*P.d := by
  have hi := h.he P.z
  rw [P.ez,P.tz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_two] at hi
  rw [h.hz] at hi ⊢
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,h.ed,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_two,P.ez] at hi
  linear_combination hi/2

lemma hd : P.H P.d = -P.z*P.T P.a+(P.δ-P.v)*P.d := by
  have hi := h.ht P.z
  rw [P.tz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_two,h.hz,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,map_sub,h.td,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    d_two,P.tz] at hi
  linear_combination hi/2

end Laws

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
