module

public import Heat.Flows.ExponentialExpansion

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

/-- The affine denominator is common to both coefficients. -/
structure Short (P : Model K) (X a : K) : Prop where
  base : P.T a = 0
  bound : Bound P X (X^2*a)

variable {P : Model K} {X Y Z a b c d f g x y z : K}

lemma Bound.short (h : Bound P X f) (hx : Line P X) (hn : X ≠ 0) :
    Short P X (f/X^2) := by
  refine ⟨by simp [Derivation.leibniz_div,h.base,hx.base],?_⟩
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hn)]
  exact h

namespace Equations
variable (h : Equations P) [CharZero K]
include h

lemma decompose (hf : P.F ≠ 0) :
    ∃ X a b, Line P X ∧ X ≠ 0 ∧ Short P X a ∧ Short P X b ∧ P.l = a+P.j*b := by
  obtain ⟨X,Y,Z,p⟩ := h.span
  obtain ⟨f,g,ha,hb,he,_⟩ := h.expansion p hf
  have hu := ha.scale h.tF h.flatF
  have hv := hb.bound.sub (ha.scale h.tε h.dε)
  refine ⟨X,_,_,p.jacobian,p.ne,hu.short p.jacobian p.ne,hv.short p.jacobian p.ne,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 p.ne)
  rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero _ p.ne),
    mul_left_comm _ P.j,mul_div_cancel₀ _ (pow_ne_zero _ p.ne)]
  have hh := (div_eq_iff h.width).mp he
  unfold Model.F
  linear_combination hh+g*h.we+f*h.ie

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
