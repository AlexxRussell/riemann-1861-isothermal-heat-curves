module

public import Heat.Flows.EulerOriginDrift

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

lemma potential : Lead S x 0 (m+m) J₀ j₀ := by
  have hn := H.velocity.origin_normal H.hyp H.velocity
  rw [H.ea] at hn
  rw [show J₀ = N₀ u₀+v₀*u₀-u₀^2-pot S x by unfold pot; ring]
  convert ((hn.add (H.drift.mul H.velocity)).sub H.velocity.sq).sub H.force using 1
  ring

lemma curvature : Lead S x 0 (m+m) G₀ g₀ := by
  have hn := H.drift.origin_normal H.hyp H.velocity
  rw [H.bd] at hn
  rw [H.hyp.gauss]
  convert (((H.velocity.mul H.drift).sub (H.drift.sq.divide
    (z := 4) ⟨d_four _,d_four _⟩)).sub (hn.divide
      (z := 2) ⟨d_two _,d_two _⟩)).sub H.potential using 1
  ring

end Initial

end Exceptional
end Shear
end Moving
end Heat.Flows
