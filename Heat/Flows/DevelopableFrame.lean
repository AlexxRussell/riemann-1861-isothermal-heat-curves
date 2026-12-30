module

public import Heat.Flows.DevelopablePlane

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

lemma vs : F.V F.s = F.m := by
  rw [F.v,h.ps,h.ls,Plane.m]
  ring

lemma ds : F.δ F.s = F.s := by
  rw [F.δ_apply,h.vs,Plane.m,inv_mul_cancel_left₀ h.nz]

lemma lv (x : K) : F.L (F.V x) = F.V (F.L x) := by
  rw [F.v,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ls,F.v]
  linear_combination F.s*h.bracket x

lemma pv (x : K) : F.P (F.V x) = F.V (F.P x)+F.l*F.P x := by
  rw [F.v,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ps,F.v]
  linear_combination -h.bracket x

lemma ld (x : K) : F.L (F.δ x) = F.δ (F.L x)-(F.a+F.q)*F.δ x := by
  simp only [Plane.δ_apply,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,h.lv,h.ll]
  have hn := h.nz
  field_simp
  ring

lemma da : F.δ F.a = -(F.a+F.q) := by
  rw [F.δ_apply,h.va]
  have hn := h.nz
  field_simp

lemma commute (x : K) : F.δ (F.D x) = F.D (F.δ x) := by
  rw [F.D_apply,F.D_apply,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.da,h.ld]
  ring

end Laws

end Developable
end Moving
end Heat.Flows
