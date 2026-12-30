module

public import Heat.Flows.TranslationODEGeometry

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K]

namespace Frame
variable (P : Frame K)

def u := P.B/P.a
def v := (P.B+P.k)/P.a
def c := (P.L-P.B)/P.a
def w := (P.B*P.D P.B + P.J + P.k*P.B)/P.a^2
def t := P.J/P.a^2

variable {P}

variable (H : P.Geometry)
include H

lemma Geometry.coeff :
    P.a*P.u = P.B ∧ P.a*P.v = P.B+P.k ∧ P.a*P.c = P.L-P.B ∧
    P.a^2*P.w = P.B*P.D P.B+P.J+P.k*P.B ∧ P.a^2*P.t = P.J := by
  simp only [u,v,c,w,t,mul_div_cancel₀ _ H.positive,mul_div_cancel₀ _ (pow_ne_zero 2 H.positive),
    and_self]

lemma Geometry.ru : P.R P.u = 0 := by
  have he := congrArg P.R H.coeff.1
  rw [Derivation.leibniz,H.translation,smul_zero,add_zero,smul_eq_mul,H.fixedB] at he
  exact (mul_eq_zero.mp he).resolve_left H.positive

lemma Geometry.du : P.D P.u = P.v+P.c := by
  have hd := congrArg P.D H.coeff.1
  rw [Derivation.leibniz,H.da,smul_eq_mul,smul_eq_mul] at hd
  apply mul_left_cancel₀ H.positive
  rw [mul_add,H.coeff.2.1,H.coeff.2.2.1,L]
  linear_combination hd-H.coeff.1

lemma Geometry.dc [CharZero K] : P.D P.c = 0 := by
  have hd := congrArg P.D H.coeff.2.2.1
  rw [Derivation.leibniz,H.da,smul_eq_mul,smul_eq_mul,mul_comm P.c P.a,
    H.coeff.2.2.1,map_sub,H.laws.2] at hd
  refine (mul_eq_zero.mp (show P.a*P.D P.c = 0 from ?_)).resolve_left H.positive
  unfold L at hd
  linear_combination hd

end Frame

end TranslationODE
end Heat.Flows
