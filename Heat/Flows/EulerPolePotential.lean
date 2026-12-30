module

public import Heat.Flows.EulerPoleDrift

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
namespace Pole
variable {S : Frame K} {x r a : K} {m : ℕ} [CharZero K]
  (H : Pole S x r m a)
include H

local notation "u₀" => u S x
local notation "v₀" => v S x
local notation "N₀" => N S x
local notation "G₀" => G S x
local notation "J₀" => J S x
local notation "E₀" => E S
local notation "D₀" => D S
local notation "p₀" => p S x

local notation "b₀" => (-(m : K)*r*a)

lemma potential : ∃ c, Lead S x r (m+(m+1)) J₀ c := by
  have hp := H.force
  have hn := H.velocity.normal H.hyp H.fixed H.velocity H.pos
  have hv := (H.drift.mul H.velocity).weight (show m+(m+1) = (m+1)+m by omega)
  have hu := H.velocity.sq.up H.fixed (show m+m < m+(m+1) by omega)
  have he : J₀ = N₀ u₀+v₀*u₀-u₀^2-pot S x := by unfold pot; ring
  rw [he]
  exact ⟨_,((hn.add hv).sub hu).sub hp⟩

lemma curvature : Lead S x r (m+1+(m+1)) G₀
    (-(m : K)*(3*m+2)*r^2*a^2/4) := by
  obtain ⟨_,hj⟩ := H.potential
  have h₁ := (H.velocity.mul H.drift).up H.fixed (show m+(m+1) < m+1+(m+1) by omega)
  have h₂ := H.drift.sq.divide (z := 4) ⟨d_four _,d_four _⟩
  have h₃ := ((H.drift.normal H.hyp H.fixed H.velocity H.pos).divide
    (z := 2) ⟨d_two _,d_two _⟩).weight (show m+1+(m+1) = m+(m+1+1) by omega)
  rw [H.hyp.gauss]
  convert ((h₁.sub h₂).sub h₃).sub (hj.up H.fixed (by omega)) using 1
  push_cast
  ring

end Pole

end Exceptional
end Shear
end Moving
end Heat.Flows
