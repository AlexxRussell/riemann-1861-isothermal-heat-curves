module

public import Heat.Flows.EulerOriginCurvature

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


namespace Exceptional
namespace Initial
variable {S : Frame K} {x a c : K} {m : ℕ} [CharZero K]
  (H : Initial S x m a c)
include H

local notation "u₀" => u S x
local notation "v₀" => v S x
local notation "N₀" => N S x
local notation "G₀" => G S x
local notation "J₀" => J S x
local notation "E₀" => E S
local notation "D₀" => D S
local notation "p₀" => p S x

local notation "b₀" => (c-((m : K)+4)*a)
local notation "j₀" => (2*a*c-(2*(m : K)+5)*a^2)
local notation "g₀" => (-(3*((m : K)+2)^2*a^2)/4+3*((m : K)+2)*a*c/2-c^2/4)

lemma balance :
    (6*(m : K)^3+34*(m : K)^2+60*(m : K)+32)*a^3-(18*(m : K)^2+68*(m : K)+60)*a^2*c+
      (11*(m : K)+20)*a*c^2-c^3 = 0 := by
  have hn := H.curvature.origin_normal H.hyp H.velocity
  rw [H.gd] at hn
  have hj := H.potential.origin_normal H.hyp H.velocity
  rw [H.jd] at hj
  have h₂ := ((H.drift.scale Lead.two).sub (H.velocity.scale Lead.four)).mul H.curvature
  have h₄ := (H.drift.sub H.transverse).mul H.potential
  have hi := (((hn.add h₂).sub hj).sub h₄).vanish H.hyp H.hyp.compatibility
  push_cast at hi
  linear_combination 2*hi

end Initial

end Exceptional
end Shear
end Moving
end Heat.Flows
