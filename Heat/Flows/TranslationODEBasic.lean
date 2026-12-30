module

public import Heat.Flows.TranslationODEBracket

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

namespace Frame
variable {P : Frame K}

variable (H : P.Geometry)
include H

lemma Geometry.basica : P.T P.a = 0 := by
  rw [T_apply,H.normal,H.translation,H.da]; ring

omit H in
lemma leaf (hf : P.T f = 0) : P.N f = P.a * P.R f + P.B * P.D f := by
  rw [T_apply] at hf
  linear_combination hf

lemma Geometry.basicL : P.T P.L = 0 := by
  rw [L,map_sub,map_sub,H.basicD H.basicB,H.basicB,H.basick]; ring

lemma Geometry.fixedL : P.R P.L = 0 := by
  rw [L,map_sub,map_sub,H.commute,H.fixedB,H.fixedk,map_zero]; ring

lemma Geometry.basicJ : P.T P.J = 0 := by
  rw [J,map_add,Derivation.leibniz,d_sq,H.basicB,H.basick,H.basicD H.basick]
  simp

lemma Geometry.fixedJ : P.R P.J = 0 := by
  rw [J,map_add,Derivation.leibniz,d_sq,H.fixedB,H.fixedk,H.commute,H.fixedk,map_zero]
  simp

lemma Geometry.ey : P.E P.y = P.J+P.y^2 := by
  have hh := H.flat
  rw [leaf H.basick,H.fixedk] at hh
  unfold J
  linear_combination -hh

lemma Geometry.linear [CharZero K] (ha : P.T a = 0) (hb : P.T b = 0) (he : a+b*P.y^2 = 0) :
    a = 0 ∧ b = 0 := by
  have hh := congrArg P.T he
  rw [map_add,ha,zero_add,Derivation.leibniz,d_sq,hb,smul_zero,add_zero,smul_eq_mul,map_zero] at hh
  have hz : b = 0 := (mul_eq_zero.mp hh).resolve_right
    (mul_ne_zero (mul_ne_zero (by norm_num) H.transverse) H.varying)
  rw [hz,zero_mul,add_zero] at he
  exact ⟨he,hz⟩

end Frame

end TranslationODE
end Heat.Flows
