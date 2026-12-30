module

public import Heat.Flows.NonzeroConstant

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

lemma rising (ha : P.δ a = -P.F) (hb : P.δ b = 1) :
    P.l ≠ 0 ∧ P.D P.l = 0 ∧ P.δ P.l = -P.w-2*P.j*P.l := by
  have hl : P.l = -P.w*b := by
    have he := h.offset ha hb
    rw [Model.F,h.eq] at he
    linear_combination h.law+he
  have hz : b ≠ 0 := by
    intro he
    rw [he,map_zero] at hb
    exact zero_ne_one hb
  refine ⟨hl.symm ▸ mul_ne_zero (neg_ne_zero.mpr h.width) hz,?_,?_⟩
  · rw [hl,Derivation.leibniz,map_neg,h.Dw,h.stationary ha hb,neg_zero,smul_zero,smul_zero,
      zero_add]
  rw [hl,Derivation.leibniz,map_neg,h.dw,h.eq,hb,smul_eq_mul,smul_eq_mul]
  ring

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
