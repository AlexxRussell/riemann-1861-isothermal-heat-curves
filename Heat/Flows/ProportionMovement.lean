module

public import Heat.Flows.ProportionProduct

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
namespace Gauge
variable {S : Frame K} {a u c n v : K} [CharZero K] (h : Gauge S a u c n v)
include h

local notation "M" => (normalize S a u c n v)

omit h [CharZero K] in
lemma r_apply (x : K) : (M).R x = n*S.R x := rfl

omit h [CharZero K] in
lemma δ_apply (x : K) : (M).δ x = (n*w S c/S.h)*S.D x := rfl

omit [CharZero K] in
lemma j_ne : (M).j ≠ 0 := mul_ne_zero (pow_ne_zero _ h.nn) h.o_ne

omit [CharZero K] in
lemma w_ne' : (M).w ≠ 0 := mul_ne_zero h.nn h.w_ne

omit h [CharZero K] in
lemma iw : (M).i*S.h = (M).w*m S := by
  change n*rate S c*S.O*S.h = n*w S c*m S
  linear_combination -n*equilibrium S c

omit [CharZero K] in
lemma l : (M).w*(M).l = n*(S.f+v) := by
  change n*w S c*((S.f+v)/w S c) = _
  rw [mul_assoc,mul_div_cancel₀ _ h.w_ne]

omit [CharZero K] in
lemma i : (M).i = (M).j ∨ ((M).i = 0 ∧ (M).w = 1) := by
  rcases h.branch with ⟨he,hu⟩|he
  · right
    exact ⟨by change n*rate S c*S.O = _; rw [he,mul_zero,zero_mul],hu⟩
  left
  change n*rate S c*S.O = n^2*S.O
  rw [he,sq]

lemma A : (M).A = 2*(M).x+2*(M).i*(M).l := by
  apply mul_left_cancel₀ (mul_ne_zero h.h_ne h.w_ne')
  have he := iw (S := S) (a := a) (u := u) (c := c) (n := n) (v := v)
  have hl := h.l
  change S.h*(M).w*(n*S.A) = S.h*(M).w*(2*(n*a)+2*(M).i*(M).l)
  linear_combination -n*(M).w*h.alpha - 2*(M).w*(M).l*he - 2*(M).w*m S*hl

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
