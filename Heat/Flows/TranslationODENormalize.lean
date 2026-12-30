module

public import Heat.Flows.TranslationODEProfiles

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]

namespace Frame
variable {P : Frame K}

variable (H : P.Geometry)
include H

omit [CharZero K] in
lemma Geometry.dw : P.w = P.u * P.D P.v + P.v^2 := by
  have hv := congrArg P.D H.coeff.2.1
  rw [Derivation.leibniz,H.da,smul_eq_mul,smul_eq_mul,map_add,mul_comm P.v P.a,H.coeff.2.1] at hv
  apply mul_left_cancel₀ (pow_ne_zero 2 H.positive)
  rw [H.coeff.2.2.2.1,mul_add,← mul_pow,H.coeff.2.1,J]
  rw [show P.a^2*(P.u*P.D P.v) = P.a*P.u*(P.a*P.D P.v) by ring,H.coeff.1]
  linear_combination -P.B*hv

omit [CharZero K] in
lemma Geometry.t : P.t = P.w-P.u*(2*P.v+P.c) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 H.positive)
  rw [H.coeff.2.2.2.2,mul_sub,H.coeff.2.2.2.1,
    show P.a^2*(P.u*(2*P.v+P.c)) = (P.a*P.u)*(2*(P.a*P.v)+P.a*P.c) by ring,
    H.coeff.1,H.coeff.2.1,H.coeff.2.2.1,L]
  ring

lemma Geometry.w : P.w = P.u*P.D (P.D P.u)+(P.D P.u-P.c)^2 := by
  rw [H.du,map_add,H.dc,add_zero,add_sub_cancel_right,H.dw]

lemma Geometry.balance : Balance P.D P.c P.u := by
  have h₀ : moment P.D P.c P.u = P.t := by
    rw [moment,← H.w,H.t,H.du]
    ring
  have ht := congrArg P.D H.coeff.2.2.2.2
  rw [Derivation.leibniz,d_sq,H.da,smul_eq_mul,smul_eq_mul] at ht
  unfold Balance
  rw [h₀,Derivation.leibniz,H.du,smul_eq_mul,smul_eq_mul]
  apply mul_left_cancel₀ (pow_ne_zero 3 H.positive)
  rw [show P.a^3*(P.u*P.D P.t+P.t*(P.v+P.c)) =
      (P.a*P.u)*(P.a^2*P.D P.t)+(P.a^2*P.t)*(P.a*P.v+P.a*P.c) by ring,
    show P.a^3 * (2*P.c*P.t) = 2*(P.a*P.c)*(P.a^2*P.t) by ring,
    H.coeff.1,H.coeff.2.1,H.coeff.2.2.1,H.coeff.2.2.2.2]
  linear_combination P.B*ht - 2*P.B*H.coeff.2.2.2.2 + H.laws.1

end Frame

end TranslationODE
end Heat.Flows
