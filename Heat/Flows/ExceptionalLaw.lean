module

public import Heat.Flows.ExceptionalDerivatives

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
namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma M : S.M = -S.B*S.h/4 := by
  have he := h.first
  unfold leading at he
  linear_combination he/8

lemma dh : S.D S.h = -S.h*(S.Q+S.h/2) := by
  have he := h.M
  rw [Frame.M,h.zero,map_zero,Frame.B,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.side] at he
  apply mul_left_cancel₀ h.oh
  linear_combination -2*he

lemma rh : S.R S.h = S.D S.f := by
  have he := h.brackets.rd S.O
  simp only [h.basic.tO,h.ro,h.side,Derivation.leibniz,smul_eq_mul,d_two] at he
  apply mul_left_cancel₀ h.oh
  linear_combination he/2

lemma rate : S.R S.h = S.h*η S := by
  rw [η,e,q,Moving.half,map_neg,h.rh]
  have hn := h.hh
  field_simp

lemma rq : S.R S.Q = -S.h*η S/2-S.D (η S) := by
  have he := h.brackets.rd S.h
  rw [h.basic.th,h.dh,h.rate,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,Moving.half,map_neg,h.rate,h.dh] at he
  apply mul_left_cancel₀ h.hh
  linear_combination -he

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
