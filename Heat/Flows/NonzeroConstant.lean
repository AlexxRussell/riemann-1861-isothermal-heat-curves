module

public import Heat.Flows.NonzeroFlat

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

lemma offset (ha : P.δ a = -P.F) (hb : P.δ b = 1) : a+P.F*b = 0 := by
  have he := h.second
  rw [h.da_zero,h.db_zero,h.motion,ha,hb] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (8:K) ≠ 0 by norm_num) (pow_ne_zero 2 h.valid))
  linear_combination he

lemma stationary (ha : P.δ a = -P.F) (hb : P.δ b = 1) : P.D b = 0 := by
  have he := congrArg P.D (h.offset ha hb)
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.DF,h.motion,ha,map_zero] at he
  apply mul_left_cancel₀ h.valid
  linear_combination he

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
