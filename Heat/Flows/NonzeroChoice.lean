module

public import Heat.Flows.NonzeroRates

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

theorem choice : (P.δ a = 0 ∧ P.δ b = 0) ∨ (P.δ a = -P.F ∧ P.δ b = 1) := by
  rcases mul_eq_zero.mp h.rates with he|he
  · left
    refine ⟨he,?_⟩
    apply mul_left_cancel₀ h.valid
    linear_combination h.sum-he
  right
  refine ⟨by linear_combination he,?_⟩
  apply mul_left_cancel₀ h.valid
  linear_combination h.sum-he

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
