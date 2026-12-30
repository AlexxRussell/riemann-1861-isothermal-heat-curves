module

public import Heat.Flows.ExponentialPrimitive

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

lemma Small.bound (h : Small P X y) : Bound P X y :=
  ⟨h.base,by rw [h.three,map_zero],fun _ ↦ h.three⟩

lemma Small.integral (h : Small P X y) (ht : P.T z = 0) (he : P.δ z = y) : Bound P X z :=
  ⟨ht,by rw [he,h.three],fun hx ↦ by rw [he,h.flat hx]⟩

namespace Equations
variable (h : Equations P)
include h

lemma parts (p : Span P X Y Z) :
    Small P X (X*(-Y/P.F-X)) ∧ Small P X (X*(Z-P.ε*Y/P.F)) := by
  have ht : P.T (-P.F⁻¹) = 0 := by simp [Derivation.leibniz_inv,h.tF]
  have hd : P.δ (-P.F⁻¹) = 0 := by simp [Derivation.leibniz_inv,h.flatF]
  have ha : P.T (P.ε/P.F) = 0 := by simp [Derivation.leibniz_div,h.tF,h.tε]
  have hb : P.δ (P.ε/P.F) = 0 := by simp [Derivation.leibniz_div,h.flatF,h.dε]
  rw [show -Y/P.F = -P.F⁻¹*Y by ring,show P.ε*Y/P.F = P.ε/P.F*Y by ring]
  exact ⟨p.jacobian.product ((p.radial.scale ht hd).minus p.jacobian),
    p.jacobian.product (p.heat.minus (p.radial.scale ha hb))⟩

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
