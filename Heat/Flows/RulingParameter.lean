module

public import Heat.Flows.RulingTraces

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
variable [CharZero K]
variable {S : Frame K} {a u A B Q C : K}

/-- Rational tilt parameter of the ruling, with its sign set by β. -/
structure Tilt (S : Frame K) (a u A B Q C y : K) : Prop where
  frame : Affine S a u
  roots : Repeated S u A B Q C
  width : B ≠ 0
  nz : y ≠ 0
  relation : B = param S * (1+y^2)
  twist : S.β = u*(param S-A)*y
  vertical : S.V = C*u*param S*(param S-Q)*y

variable (H : Affine S a u) (h : Repeated S u A B Q C)
include H h

omit [CharZero K] in
lemma Affine.tilt (real : ∀ y : K, 1+y^2 ≠ 0) : ∃ y, Tilt S a u A B Q C y := by
  let y := S.β/(u*(param S-A))
  have hn := H.avoid h.left
  have ha := mul_ne_zero h.slope hn
  have hy : S.β = u*(param S-A)*y := (mul_div_cancel₀ _ ha).symm
  have he : B = param S * (1+y^2) := by
    have hs := h.square
    unfold norm at hs
    rw [hy] at hs
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination -hs
  refine ⟨y,H,h,?_,div_ne_zero H.beta_ne ha,he,hy,?_⟩
  · rw [he]
    exact mul_ne_zero H.param_ne (real y)
  · have hr := h.ratio
    rw [hy] at hr
    apply mul_left_cancel₀ hn
    linear_combination hr

end Shear
end Moving
end Heat.Flows
