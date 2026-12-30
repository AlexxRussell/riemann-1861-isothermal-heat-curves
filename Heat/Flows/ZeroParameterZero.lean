module

public import Heat.Flows.ZeroParameterConstraint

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

variable [CharZero K] (h : Equations P)
include h

lemma regular (hi : P.i = P.j) (hf : P.F = 0) (hl : P.l = P.j*y) :
    Pole.RegularBalance P y := by
  intro p s hp l
  have hg : Pole.Poly P.δ p P.j⁻¹ := Pole.affine hp (by rw [reciprocal h hi hf,d_two])
  rw [transform h hi hf hl]
  exact ((Pole.Low.left (.const (d_three _)) l.second).sub
    (Pole.Low.left (Pole.poly_num _ _ _) l.side₁)).sub (Pole.Low.left hg l.side₂)

set_option maxHeartbeats 1200000 in
lemma force_degree (hi : P.i = P.j) (hf : P.F = 0) (hl : P.l = P.j*y)
    (ht : P.T y = 0) (hd : P.δ (P.δ (P.δ (P.δ y))) = 0) : P.δ (P.δ (P.δ y)) = 0 := by
  have hk : P.δ (P.δ (P.δ (P.δ (P.D y)))) = 0 := by
    rw [h.commute ht,h.commute (h.tδ ht),h.commute (h.tδ (h.tδ ht)),
      h.commute (h.tδ (h.tδ (h.tδ ht))),hd,map_zero]
  have he := congrArg P.δ (congrArg P.δ (congrArg P.δ (transform h hi hf hl)))
  unfold Pole.main at he
  have h₇ : P.δ 7 = 0 := by simpa using P.δ.map_natCast 7
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,d_two,d_three,h₇,hd,hk,
    reciprocal h hi hf,map_zero,mul_zero,add_zero,zero_add,sub_zero] at he
  have hv : 10*(P.δ (P.δ (P.δ y)))^2 = 0 := by linear_combination he
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_left (by norm_num))

lemma quadratic (hi : P.i = P.j) (hf : P.F = 0) :
    P.δ (P.δ (P.δ (P.l/P.j))) = 0 := by
  obtain ⟨X,Y,Z,p⟩ := h.span
  have he := integral h hi hf p
  have hg := reciprocal h hi hf
  have ht : P.T (P.l/P.j) = 0 := by simp [Derivation.leibniz_div,h.tl,h.tj]
  by_cases hs : P.δ X = 0
  · exact force_degree h hi hf (mul_div_cancel₀ _ h.nz).symm ht
      (constant_slope p.ne hs p.radial p.heat hg he)
  exact Pole.numerator h p.jacobian hs ht
    (regular h hi hf (mul_div_cancel₀ _ h.nz).symm)
    (integral_quartic p.jacobian p.radial p.heat hg he)

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
