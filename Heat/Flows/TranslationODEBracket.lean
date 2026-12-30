module

public import Heat.Flows.TranslationODEFrame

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

lemma Geometry.angular_eq (f : K) : P.E f = P.y*P.D f := by
  rw [D_apply,mul_inv_cancel_left₀ H.transverse]

lemma Geometry.da : P.D P.a = P.a := by
  apply mul_left_cancel₀ H.transverse
  rw [← H.angular_eq,H.angular,mul_comm]

lemma Geometry.fixedy : P.R P.y = 0 := by
  have hh := H.commuteE P.a
  rw [H.angular,Derivation.leibniz,H.translation,map_zero,smul_zero,add_zero,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left H.positive

lemma Geometry.commute (f : K) : P.R (P.D f) = P.D (P.R f) := by
  have hh := H.commuteE f
  rw [H.angular_eq f,Derivation.leibniz,H.fixedy,smul_zero,add_zero,smul_eq_mul,
    H.angular_eq (P.R f)] at hh
  exact mul_left_cancel₀ H.transverse hh

lemma Geometry.ny : P.N P.y = P.L*P.y := by
  have hh := H.bracket P.a
  rw [H.angular,H.normal,Derivation.leibniz,Derivation.leibniz,H.angular,H.normal,
    H.angular_eq P.B] at hh
  simp only [smul_eq_mul] at hh
  apply mul_left_cancel₀ H.positive
  unfold L
  linear_combination hh

lemma Geometry.bracketD (f : K) :
    P.N (P.D f)-P.D (P.N f) = -P.N f - (P.k+P.L)*P.D f := by
  have hh := H.bracket f
  rw [H.angular_eq f,Derivation.leibniz,smul_eq_mul,smul_eq_mul,H.ny,H.angular_eq (P.N f)] at hh
  apply mul_left_cancel₀ H.transverse
  linear_combination hh

lemma Geometry.fibre (f : K) :
    P.T (P.D f)-P.D (P.T f) = -P.T f := by
  simp only [T_apply,map_sub,Derivation.leibniz,smul_eq_mul,H.da,H.commute]
  have hh := H.bracketD f
  unfold L at hh
  linear_combination hh

lemma Geometry.basicD (hf : P.T f = 0) : P.T (P.D f) = 0 := by
  have hh := H.fibre f
  rwa [hf,map_zero,sub_zero,neg_zero] at hh

lemma Geometry.basicR (hf : P.T f = 0) : P.T (P.R f) = 0 := by
  have hh := congrArg P.R hf
  simp only [T_apply,map_sub,Derivation.leibniz,smul_eq_mul,H.translation,H.fixedB,
    H.commute,H.commuteN,map_zero,mul_zero,add_zero] at hh
  exact hh

end Frame

end TranslationODE
end Heat.Flows
