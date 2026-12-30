module

public import Heat.Flows.ShearBalanceMinimal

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

lemma t : P.t = -P.l*P.m/4 := by
  apply mul_left_cancel₀ h.hl
  linear_combination h.toSystem.e4/8

lemma z : P.z = -P.l*P.n/4 := by
  have he := h.toSystem.e5
  rw [h.t,h.hd] at he
  apply mul_left_cancel₀ h.hl
  linear_combination -he/12

lemma Y : 20*P.l*P.Y+P.m*P.n = 0 := by
  have he := h.toSystem.e6
  rw [h.hd,h.t,h.z,h.hr,h.hi] at he
  apply mul_left_cancel₀ h.hl
  linear_combination 2*he

lemma derivative : W S P.o 1 P.n+P.Y*P.n = 0 := by
  have hz := congrArg (D S) h.z
  rw [h.hz,Derivation.leibniz_div_const _ _ _ (d_four _),smul_eq_mul,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_neg] at hz
  have hr := h.hr
  apply mul_left_cancel₀ h.hl
  unfold W at hr ⊢
  push_cast at hr ⊢
  linear_combination 4*hz-P.n*hr

end Leading

end Exceptional
end Shear
end Moving
end Heat.Flows
