module

public import Heat.Flows.ZeroParameterCompare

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
namespace Profile
variable {P : Model K} {a b d : K}
variable [CharZero K] (p : Profile P a b d) (h : Equations P)
include p h

set_option maxHeartbeats 1300000 in
lemma balance :
    e₂ a b = 0 ∧ e₃ a b d (P.D d) (P.D (P.D d)) = 0 ∧
      e₄ a b d (P.D d) (P.D (P.D d)) = 0 ∧ e₅ a b d (P.D d) (P.D (P.D d)) = 0 := by
  have hnat (k : ℕ) [k.AtLeastTwo] : P.δ (OfNat.ofNat k : K) = 0 := P.δ.map_natCast k
  have he := p.comparison h
  refine coefficients h p.j p.F ?_ ?_ ?_ ?_ he
  all_goals
    simp [e₂,e₃,e₄,e₅,Derivation.leibniz,Derivation.leibniz_div,hnat,p.first.constant,
      p.middle.constant,p.last.constant,p.last.D h,p.last.DD h]

lemma split : a = 0 ∨ b = 1/2 := by
  have he := (p.balance h).1
  unfold e₂ at he
  have hu : a^3*(2*b-1) = 0 := by linear_combination -441*he/2560
  rcases mul_eq_zero.mp hu with ha|hb
  · left; by_contra hn; exact pow_ne_zero 3 hn ha
  exact .inr (by linear_combination hb/2)

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
