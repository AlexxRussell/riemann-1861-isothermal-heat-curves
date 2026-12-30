module

public import Heat.Flows.NonzeroLeading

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


namespace Nonzero
namespace Pair
variable {P : Model K} {a b : K}
variable [CharZero K] (h : Pair P a b)
include h

lemma flat_theta (ha : P.δ a = 0) (hb : P.δ b = 0) :
    4*P.θ = P.j*P.w*(3*P.F^2*b^2-8*P.F*b^2*P.j+4*b^2*P.j^2+2*b*P.j-1) := by
  have hg := h.gamma
  have hl := h.flat_l ha hb
  have hr : P.R P.l = P.j*(-(P.F*b-1)^2)+b*(2*P.j*P.w*P.l) := by
    have he := congrArg P.R h.law
    rw [map_add,h.fixed ha hb,map_neg,Derivation.map_one_eq_zero,Derivation.leibniz,
      smul_eq_mul,smul_eq_mul,h.rb ha hb,h.rj,neg_zero,zero_add] at he
    exact he
  rw [Model.Γ,h.eq,h.flat_x ha hb,hr,h.law,h.fixed ha hb] at hg
  rw [Equations.width_eq h.eq] at hg hl ⊢
  linear_combination 4*hg+hl

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
