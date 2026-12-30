module

public import Heat.Flows.ShearLimitActive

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

variable [CharZero K] {P : Patch K} {a u c n v x z : K}

theorem Gauge.translation (h : Gauge P.frame a u c n v)
    (hr : P.Regular) (hi : FiveSquares K) (p : Jets P.P P.frame x z) :
    Symmetry P := by
  have he := h.equations hr.coordinates hr.scales p
  have hj := h.active rfl hr hi.anisotropic p
  by_cases hf : (normalize P.frame a u c n v).F = 0
  · have hd := h.discriminant (Vanishing.classification he hj hf)
    obtain ⟨_,_,hk⟩ := double_root h.toLaw (nonzero h hi hf hd) hd
    exact h.toAffine.symmetry hk hr hi.anisotropic p
  obtain ⟨hu,hd⟩ := Nonzero.classification he hj hf
  exact symmetry h hr hi.anisotropic p hu hd

theorem Law.translation (h : Law P.frame a u c)
    (hr : P.Regular) (hi : FiveSquares K) (p : Jets P.P P.frame x z) :
    Symmetry P := by
  obtain ⟨_,_,hg⟩ := h.gauge
  exact hg.translation hr hi p

end Proportion
end Shear
end Moving
end Heat.Flows
