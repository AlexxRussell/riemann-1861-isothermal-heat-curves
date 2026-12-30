module

public import Heat.Flows.ExponentialNormalize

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

namespace Equations
variable {P : Model K} {X Y Z a b c d f g x y z : K}
variable (h : Equations P)
include h

variable [CharZero K]

lemma inverse (hw : P.w = 1) : P.δ (P.j⁻¹) = -(2*P.j⁻¹) := by
  rw [Derivation.leibniz_inv,h.dj,hw,mul_one,smul_eq_mul]
  have hn := h.nz
  field_simp

lemma lift (hw : P.w = 1)
    (ha : Fraction P.δ a) (hb : Fraction P.δ b) (hc : Fraction P.δ c)
    (he : a+P.j*b+P.j^2*c = 0) : c = 0 := by
  refine (powers2 (h.inverse hw) (inv_ne_zero h.nz) hc hb ha ?_).1
  have hn := h.nz
  field_simp
  linear_combination he

omit [CharZero K] in
lemma Dx (ha : Short P X a) (hx : Line P X) (hn : X ≠ 0) :
    Fraction P.δ (P.D (P.δ a)) := by
  rw [← h.commute ha.base]
  exact (h.horizontal ha hx hn).derivative

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
