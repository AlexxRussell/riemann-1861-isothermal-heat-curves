module

public import Heat.Flows.NonzeroShape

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


open Nonzero
def firstCoeff (x L : K) := L+x^2/3
def lastCoeff (x L U : K) := U/6-2*x*L/3+2*x^3/27
def root (Q W : K) := -3*W/(2*Q)

variable [CharZero K] {Q W : K}

lemma root_eq (h : 4*Q^3-27*W^2 = 0) :
    Q = 3*(root Q W)^2 ∧ W = -2*(root Q W)^3 := by
  by_cases hq : Q = 0
  · rw [hq] at h ⊢
    have hw : W = 0 := sq_eq_zero_iff.mp (by linear_combination -h/27)
    simp [root,hw]
  have hr : Q = 3*(root Q W)^2 := by
    unfold root
    field_simp
    linear_combination h
  have hl : 2*Q*root Q W = -3*W := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hq)
  exact ⟨hr,by linear_combination hl/3-2*root Q W*hr/3⟩

end Proportion
end Shear
end Moving
end Heat.Flows
