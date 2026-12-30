module

public import Heat.Flows.NonzeroStationary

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

lemma tuning (ha : P.δ a = 0) (hb : P.δ b = 0) : P.F*b = 1 := by
  have he := h.resonance ha hb
  have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (show (3:K) ≠ 0 by norm_num) h.valid) h.nz) (pow_ne_zero 2 h.width)
  rw [mul_assoc] at he
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn) with hw|hw
  · have hi := sub_eq_zero.mp hw
    have ht := congrArg P.D hi
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.DF,h.riccati ha hb,hi,d_two] at ht
    exact (h.valid (by linear_combination -ht)).elim
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw)

lemma special_l (ha : P.δ a = 0) (hb : P.δ b = 0) :
    4*P.L = -3*(b*P.j*P.w)^2 := by
  rw [h.flat_l ha hb,h.tuning ha hb]
  ring

lemma special (ha : P.δ a = 0) (hb : P.δ b = 0) : P.l = -b*P.w := by
  have hi := h.tuning ha hb
  rw [Model.F,h.eq] at hi
  rw [h.law,h.fixed ha hb]
  linear_combination hi

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
