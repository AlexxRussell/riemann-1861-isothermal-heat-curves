module

public import Heat.Flows.ExponentialShear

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

namespace Gauge
variable {S : Frame K} {a u c n v : K} [CharZero K] (h : Gauge S a u c n v)
include h

local notation "M" => (normalize S a u c n v)

lemma no_zero {P : Patch K} {x z : K} (hs : S = P.frame)
    (hr : P.Regular) (hi : Anisotropic K) (p : Jets P.P P.frame x z) :
    S.M ≠ 0 := by
  subst S
  intro hz
  have hj := h.equations hr.coordinates hr.scales p
  have ht := h.i_eq
  rw [hz,mul_zero,zero_div] at ht
  have he : n^2*P.frame.L = (n*a)^2 := hj.collapse ht
  rw [mul_pow] at he
  have hl := mul_left_cancel₀ (pow_ne_zero _ h.nn) he
  obtain ⟨y,hy⟩ := h.toAffine.tilt (h.toLaw.vanishing hz hl) hi.one
  exact (hy.descend hr hi p).1 rfl

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
