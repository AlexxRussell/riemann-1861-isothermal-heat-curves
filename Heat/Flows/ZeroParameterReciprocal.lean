module

public import Heat.Flows.PoleReduction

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

open TranslationODE


namespace Vanishing
variable {P : Model K} {X Y Z a b c d f g x y z : K}

lemma width (hi : P.i = P.j) (hf : P.F = 0) : P.w = -P.j := by
  rw [Equations.width_eq hi,hf,zero_sub]

variable (h : Equations P)
include h

lemma reciprocal (hi : P.i = P.j) (hf : P.F = 0) : P.δ (P.j⁻¹) = 2 := by
  have hn := h.nz
  have he := congrArg P.δ (mul_inv_cancel₀ hn)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dj,width hi hf,
    Derivation.map_one_eq_zero] at he
  apply mul_left_cancel₀ hn
  linear_combination he+2*P.j*(mul_inv_cancel₀ hn)

lemma ti : P.T (P.j⁻¹) = 0 := by simp [Derivation.leibniz_inv,h.tj]
lemma Di : P.D (P.j⁻¹) = 0 := by simp [Derivation.leibniz_inv,h.Dj]

lemma integral (hi : P.i = P.j) (hf : P.F = 0) (p : Span P X Y Z) :
    P.δ (X^2*(P.l/P.j)) = X*(Z-P.j⁻¹*Y+X) := by
  have he := h.span_product p
  rw [width hi hf,div_neg_eq_neg_div,div_neg_eq_neg_div,map_neg] at he
  rw [← mul_div_assoc]
  have hn := h.nz
  field_simp at he
  field_simp
  linear_combination -he

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
