module

public import Heat.Flows.DevelopableThird

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Laws

variable {F : Plane K} (h : Laws F)
include h

lemma vm : F.V F.m = F.t₁*F.m := by
  have hr : F.t₁*F.l = F.l^2 + F.V F.l := by
    rw [Plane.t₁,add_mul,div_mul_cancel₀ _ h.nz,sq]
  rw [Plane.m,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.vs,Plane.m]
  linear_combination -F.s*hr

lemma transport :
    F.V (F.P F.m-F.p*F.m) = (F.t₁-F.l)*(F.P F.m-F.p*F.m) := by
  have he := h.pv F.m
  rw [h.vm,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.pt] at he
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.vm]
  linear_combination -he

lemma pc : F.P F.c = -F.l*F.q := by
  have he := h.vc
  rw [F.v,h.lc,Plane.d,Plane.m] at he
  apply mul_left_cancel₀ h.width
  linear_combination he

lemma sum_ne (ha : F.a ≠ 0) : F.a+F.q ≠ 0 := by
  intro he
  have hi := h.bc ha
  unfold Plane.d at hi
  apply mul_ne_zero ha (h.en ha)
  unfold Plane.e
  unfold Plane.c at hi
  linear_combination F.m*he - hi

end Laws

end Developable
end Moving
end Heat.Flows
