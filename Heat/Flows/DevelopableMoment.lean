module

public import Heat.Flows.DevelopableFrame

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

lemma mn : F.m ≠ 0 := mul_ne_zero h.nz h.width

lemma lc : F.L F.c = 0 := by
  rw [Plane.c,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ls,h.la]
  ring

lemma lm : F.L F.m = F.d := by
  rw [Plane.d,Plane.m,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ls,h.ll]
  ring

lemma numerator : F.L (F.p*F.m) = 0 := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.lm,h.lp,Plane.d]
  ring

lemma ld_const : F.L F.d = 0 := by
  rw [Plane.d,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.lq,h.lm,Plane.d]
  ring

lemma lb : F.L F.b = 0 := by
  simp [Plane.b,Derivation.leibniz_div,h.ld_const,h.lc]

lemma vc : F.V F.c = -F.d := by
  rw [Plane.c,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.vs,h.va,Plane.d,Plane.m]
  ring

variable (ha : F.a ≠ 0)
include ha

lemma cn : F.c ≠ 0 := mul_ne_zero ha h.width

lemma bc : F.b*F.c = -F.d := div_mul_cancel₀ _ (h.cn ha)

lemma le : F.L F.e = 0 := by
  rw [Plane.e,map_sub,h.lm,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.lb,h.ls]
  have hi := h.bc ha
  unfold Plane.c at hi
  linear_combination hi

lemma en : F.e ≠ 0 := by
  intro he
  have h₁ : F.q = -F.a := by
    have hi := h.bc ha
    have hx : F.m = F.b*F.s := sub_eq_zero.mp he
    unfold Plane.c Plane.d at hi
    apply mul_left_cancel₀ h.mn
    linear_combination hi + F.a*hx
  have h₂ := h.pq
  rw [h₁,map_neg] at h₂
  have h₃ := h.va
  rw [F.v,h.la,h₁] at h₃
  apply pow_ne_zero 2 ha
  linear_combination h₃ + F.s*h₂

end Laws

end Developable
end Moving
end Heat.Flows
