module

public import Heat.Flows.DevelopableMoment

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

variable (ha : F.a ≠ 0)
include ha

lemma unit : F.T F.s = 1 := by
  rw [F.T_apply,h.ls,neg_mul,← Plane.c,inv_mul_cancel₀ (neg_ne_zero.mpr (h.cn ha))]

lemma constant {x : K} : F.T x = 0 ↔ F.L x = 0 := by
  simp [F.T_apply,h.cn ha]

omit h ha in
lemma ground {x : K} (hx : F.L x = 0) : Regular F.T F.s x x := by
  exact .basic (by rw [F.T_apply,hx,mul_zero])

lemma limit_m : Regular F.T F.s F.m F.e := by
  have hh := (ground (h.le ha)).add ((ground h.lb).mul Regular.param)
  rw [mul_zero,add_zero,show F.e+F.b*F.s = F.m from sub_add_cancel _ _] at hh
  exact hh

lemma euler [CharZero K] : Euler F.T F.δ F.s := by
  refine ⟨h.unit ha,h.ds,fun x hx => ?_⟩
  have hr : F.L (F.V x) = 0 := by rw [h.lv,(h.constant ha).mp hx,map_zero]
  have hg := (Regular.param.mul (ground hr)).div (h.unit ha) (h.limit_m ha) (h.en ha)
  rw [zero_mul,zero_div] at hg
  rw [F.δ_apply,show F.l⁻¹*F.V x = F.s*F.V x/F.m by
    unfold Plane.m
    have hn := h.width
    have hl := h.nz
    field_simp]
  exact hg

lemma limit_q [CharZero K] : Regular F.T F.s F.q (F.d/F.e) := by
  have hh := (ground h.ld_const).div (h.unit ha) (h.limit_m ha) (h.en ha)
  rw [show F.d/F.m = F.q from mul_div_cancel_right₀ _ h.mn] at hh
  exact hh

lemma limit_p [CharZero K] : Regular F.T F.s F.p (F.p*F.m/F.e) := by
  have hh := (ground h.numerator).div (h.unit ha) (h.limit_m ha) (h.en ha)
  rw [mul_div_cancel_right₀ _ h.mn] at hh
  exact hh

end Laws

end Developable
end Moving
end Heat.Flows
