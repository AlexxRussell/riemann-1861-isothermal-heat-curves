module

public import Heat.Flows.AdaptedRates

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

variable {E : Triad K} {O z H J y : K}
  {X Y : Derivation ℤ K K} {a b c d f g : K}

lemma Mixed.normalize [CharZero K] (m : Scaled E O z H J y) (h : Mixed E X a b c)
    {p q r L : K} (hn : L ≠ 0)
    (hp : a+y*b = L*p*(H*J)) (hq : b-y*a = L*q*(H*J))
    (hr : c*(1+y^2)+X y*z⁻¹ = L*r*J^2) :
    Angles (tiltFrame E H J y) (L⁻¹ • X) p q r := by
  have h₁ := (h.scaled m).smul L⁻¹
  have h₂ := mul_ne_zero m.nonzero m.nz
  rwa [hp,hq,hr,mul_div_cancel_right₀ _ h₂,mul_div_cancel_right₀ _ h₂,
    mul_div_cancel_right₀ _ (pow_ne_zero _ m.nz),inv_mul_cancel_left₀ hn,inv_mul_cancel_left₀ hn,
    inv_mul_cancel_left₀ hn] at h₁

end Shear
end Moving
end Heat.Flows
