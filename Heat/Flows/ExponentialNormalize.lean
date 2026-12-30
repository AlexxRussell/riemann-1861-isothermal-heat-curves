module

public import Heat.Flows.ExponentialDecompose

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

variable {P : Model K} {X Y Z a b c d f g x y z : K}

lemma Line.finite (hx : Line P X) : FiniteOrder P.δ X := .next (.const hx.two)
lemma Bound.finite (hb : Bound P X y) : FiniteOrder P.δ y :=
  .next (.next (.next (.const hb.four)))

lemma Short.rational (ha : Short P X a) (hx : Line P X) (hn : X ≠ 0) :
    Fraction P.δ a := by
  refine ⟨X^2,pow_ne_zero _ hn,?_,ha.bound.finite⟩
  rw [sq]
  exact hx.finite.mul hx.finite

namespace Equations
variable (h : Equations P)
include h

lemma along (ht : P.T a = 0) (ha : FiniteOrder P.δ a) : FiniteOrder P.δ (P.D a) := by
  induction ha with
  | zero => rw [map_zero]; exact .zero
  | next _ ih =>
    apply FiniteOrder.next
    rw [h.commute ht]
    exact ih (h.tδ ht)

lemma horizontal (ha : Short P X a) (hx : Line P X) (hn : X ≠ 0) :
    Fraction P.δ (P.D a) := by
  have hd := Fraction.of_finite (h.along ha.bound.base ha.bound.finite)
  have he := Fraction.of_finite (h.along hx.base hx.finite)
  have ha' := ha.rational hx hn
  have hx' := Fraction.of_finite hx.finite
  have hi := (hd.sub (((Fraction.two _).mul hx').mul (he.mul ha'))).div hx'.sq
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,
    show X^2*P.D a+a*(2*X*P.D X)-2*X*(P.D X*a) = X^2*P.D a by ring,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hn)] at hi
  exact hi

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
