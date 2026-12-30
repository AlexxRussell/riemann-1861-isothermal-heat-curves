module

public import Heat.Flows.NonzeroRoots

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

lemma flat_result (ha : P.δ a = 0) (hb : P.δ b = 0) :
    P.U ≠ 0 ∧ disc P.x P.L P.U = 0 := by
  have hr := h.tuning ha hb
  have hn : b ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hr
    exact zero_ne_one hr
  have hl := h.special_l ha hb
  have hi := (eq_div_iff (by norm_num : (4:K) ≠ 0)).mpr ((mul_comm P.L _).trans hl)
  rw [h.special_u ha hb,h.flat_x ha hb,hi]
  refine ⟨mul_ne_zero (by norm_num) (pow_ne_zero _
    (mul_ne_zero (mul_ne_zero hn h.nz) h.width)),?_⟩
  unfold disc
  ring

lemma rising_result (ha : P.δ a = -P.F) (hb : P.δ b = 1) :
    P.U ≠ 0 ∧ disc P.x P.L P.U = 0 := by
  have hl := h.rising_l ha hb
  have hi := (eq_div_iff (by norm_num : (4:K) ≠ 0)).mpr ((mul_comm P.L _).trans hl)
  rw [h.rising_u ha hb,h.rising_x ha hb,hi]
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ h.nz)) h.width) (pow_ne_zero _ (h.rising ha hb).1),?_⟩
  unfold disc
  ring

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
