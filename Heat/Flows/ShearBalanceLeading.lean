module

public import Heat.Flows.ShearBalanceRatio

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
namespace Leading
variable {S : Frame K} {x : K} {P : Table K} [CharZero K] (h : Leading S x P)
include h

lemma m : D S P.m = 0 := by
  have ht : W S P.o (-1) P.t = -P.l*D S P.m/4 := by
    have hr := h.steady
    rw [h.t]
    unfold W at hr ⊢
    rw [Derivation.leibniz_div_const _ _ _ (d_four _),smul_eq_mul,
      Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_neg]
    linear_combination -(P.m/4)*hr
  have he := h.toSystem.e7
  rw [h.hd,h.hi,h.hj,h.fixed,h.vanishing,h.steady,ht] at he
  apply mul_left_cancel₀ h.hl
  linear_combination he/2

lemma tail :
    P.z = 0 ∧ P.i = 0 ∧ P.j = 0 ∧ P.k = 0 ∧ P.L = 0 := by
  rw [h.z,h.hi,h.hj,h.hk,h.hL,h.fixed,h.vanishing]
  simp [W]

lemma velocity_form :
    u S x = P.l*x+P.m*x^2+P.o*x^4 ∧
    v S x = -3*P.l*x-2*P.m*x^2 := by
  rw [h.velocity,h.toSystem.v,h.hd,h.vanishing]
  constructor <;> ring

end Leading

end Exceptional
end Shear
end Moving
end Heat.Flows
