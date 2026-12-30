module

public import Heat.Flows.NonzeroChoice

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

lemma fixed (ha : P.δ a = 0) (hb : P.δ b = 0) : a = -1 := by
  have he := h.second
  rw [h.da_zero,h.db_zero,h.motion,ha,hb] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (16:K) ≠ 0 by norm_num) (pow_ne_zero 2 h.valid))
  linear_combination he

lemma riccati (ha : P.δ a = 0) (hb : P.δ b = 0) : P.D b = -(P.F*b-1)^2 := by
  have he := h.third
  rw [h.db_zero,h.motion,ha,hb,h.fixed ha hb] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (-24:K) ≠ 0 by norm_num) h.valid)
  linear_combination he

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
