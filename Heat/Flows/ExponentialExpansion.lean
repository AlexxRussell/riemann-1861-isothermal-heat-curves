module

public import Heat.Flows.ExponentialBounds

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

lemma expansion (p : Span P X Y Z) (hf : P.F ≠ 0) :
    ∃ f g, Bound P X f ∧ Small P X g ∧ X^2*P.l/P.w = f+P.e*g ∧
      P.δ f = X*(-Y/P.F-X) := by
  obtain ⟨ha,hb⟩ := h.parts p
  have ct : P.T (2*P.F) = 0 := by simp [Derivation.leibniz,d_two,h.tF]
  have cd : P.δ (2*P.F) = 0 := by simp [Derivation.leibniz,d_two,h.flatF]
  obtain ⟨g,hg,he⟩ := h.shift hb ct cd (mul_ne_zero two_ne_zero hf)
  let f := X^2*P.l/P.w-P.e*g
  have ht : P.T f = 0 := by
    simp [f,Derivation.leibniz_div,Derivation.leibniz,h.tw,h.tl,h.te,hg.base,p.jacobian.base]
  have hd : P.δ f = X*(-Y/P.F-X) := by
    unfold f
    rw [map_sub,h.split p hf,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.de]
    linear_combination -P.e*he
  exact ⟨f,g,ha.integral ht hd,hg,by unfold f; ring,hd⟩

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
