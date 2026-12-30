module

public import Heat.Flows.NonzeroPositive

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

lemma flat_x (ha : P.δ a = 0) (hb : P.δ b = 0) : P.x = 3*b*P.j*P.w/2 := by
  rw [h.radialX,Model.radialX,h.law,h.fixed ha hb,map_add,map_neg,Derivation.map_one_eq_zero,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dj,hb]
  ring

lemma flat_l (ha : P.δ a = 0) (hb : P.δ b = 0) :
    4*P.L = 3*P.j*P.w*((P.F*b-1)^2-b^2*P.j*P.w) := by
  have he := h.rx
  have hn : P.R 3 = 0 := d_three _
  rw [h.eq,h.flat_x ha hb] at he
  simp only [Moving.half,Derivation.leibniz,smul_eq_mul,hn,h.rj,h.rw,h.rb ha hb] at he
  rw [h.law,h.fixed ha hb,Equations.width_eq h.eq] at he
  rw [Equations.width_eq h.eq]
  linear_combination 2*he

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
