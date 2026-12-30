module

public import Heat.Flows.ProportionMoment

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


namespace Proportion
variable {S : Frame K} {a u c : K}

variable [CharZero K] (h : Law S a u c)
include h

lemma Law.d_w : S.D (w S c) = -2*w S c*m S := by
  rw [w,h.dscale,← h.scale]
  ring

omit [CharZero K] in
lemma Law.tw : S.T (w S c) = 0 := by simp [w,Derivation.leibniz,h.tc,h.basic.tB]

omit [CharZero K] in
lemma Law.trate : S.T (rate S c) = 0 := by simp [rate,Derivation.leibniz,h.tc,h.tm]

omit [CharZero K] in
lemma Law.rate_zero (he : rate S c = 0) : m S = 0 := (mul_eq_zero.mp he).resolve_left h.nz

lemma Law.half (he : rate S c = 0) : S.A = 2*a := by
  have hi := h.rate_r
  rw [he,map_zero,mul_zero] at hi
  apply mul_left_cancel₀ (mul_ne_zero h.nz h.h_ne)
  linear_combination -2*hi

lemma Law.compatible :
    w S c*S.R (rate S c)+rate S c*S.R (w S c) =
      -(S.A-2*a)*w S c*rate S c := by
  rw [w,rate,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,h.rc,Frame.B,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ro]
  have he := h.balance
  unfold w Frame.B at he
  linear_combination S.O*c^2*he

end Proportion
end Shear
end Moving
end Heat.Flows
