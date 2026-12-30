module

public import Heat.Flows.NonzeroSlope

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

lemma da_zero : P.δ (P.D a) = 0 := by linear_combination h.evolution-2*h.rates

lemma db_zero : P.δ (P.D b) = 0 := by
  have he := congrArg P.D h.sum
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.DF,
    ← h.commute h.left.base,← h.commute h.right.base,h.da_zero,map_zero] at he
  apply mul_left_cancel₀ h.valid
  linear_combination he

lemma motion : P.D a = -2*(P.F+P.δ a)*(1+a) := by
  have he := h.first
  rw [h.da_zero] at he
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 h.valid))
  linear_combination he

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
