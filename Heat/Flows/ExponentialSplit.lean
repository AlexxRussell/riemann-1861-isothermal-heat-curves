module

public import Heat.Flows.ExponentialParameter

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

lemma span_product (p : Span P X Y Z) :
    P.δ (X^2*P.l/P.w) = X*(P.j*Z-Y-X*P.w)/P.w := by
  rw [Derivation.leibniz_div,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,h.dw]
  have hn := h.width
  field_simp
  linear_combination P.w*X*p.eqn

lemma split (p : Span P X Y Z) (hf : P.F ≠ 0) :
    P.δ (X^2*P.l/P.w) = X*(-Y/P.F-X)+P.e*(X*(Z-P.ε*Y/P.F)) := by
  rw [h.span_product p]
  have hn := h.width
  rw [Model.e]
  field_simp
  unfold Model.F
  linear_combination X*Y*h.ie

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
