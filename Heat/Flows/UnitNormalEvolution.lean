module

public import Heat.Flows.UnitNormalFrames

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

namespace Patch
variable {U : Patch K} {x y : K} [CharZero K]

namespace Parallel
variable (h : U.Parallel)
include h

lemma ra : h.frameBase.R (U.frame.α/U.H) =
    -(U.frame.α/U.H)^2 - 3*(U.frame.β/U.H)^2 := by
  have he := h.curvature.ra
  rw [h.B,map_zero] at he
  change U.R U.frame.α = _ - _ - U.frame.α^2 + U.f*U.frame.α - 3*U.frame.β^2 at he
  rw [h.scaled,he]
  ring

lemma rγ : h.frameBase.R (U.frame.γ/U.H) =
    (U.frame.β/U.H)^2-(U.frame.γ/U.H)^2 := by
  have he := h.curvature.rg
  rw [h.B] at he
  change U.R U.frame.γ = U.frame.β^2 - U.frame.γ^2 + U.f*U.frame.γ - _ at he
  rw [h.scaled,he]
  ring

lemma rb : h.surface.P.R h.surface.β = -2*h.surface.γ*h.surface.β := by
  have he := h.curvature.rb
  rw [h.B] at he
  change U.R U.frame.β = (U.f-2*U.frame.γ)*U.frame.β - _ at he
  rw [h.gamma]
  change h.frameBase.R (U.frame.β/U.H) = -2*(U.frame.γ/U.H)*(U.frame.β/U.H)
  rw [h.scaled,he]
  ring

lemma sides :
    h.surface.P.R h.surface.α = -h.surface.α^2-3*h.surface.β^2 ∧
    h.surface.P.R h.surface.γ = h.surface.β^2-h.surface.γ^2 := by
  rw [h.alpha,h.gamma]
  exact ⟨h.ra,h.rγ⟩

lemma rg : h.surface.P.R h.surface.g = -h.surface.g^2/2-2*h.surface.U := by
  obtain ⟨ha,hg⟩ := h.sides
  simp only [Surface.α,Surface.γ,map_add,map_sub,half,Surface.U] at ha hg ⊢
  linear_combination ha + hg

lemma rx : h.surface.P.R h.surface.x = -h.surface.g*h.surface.x-2*h.surface.β^2 := by
  obtain ⟨ha,hg⟩ := h.sides
  simp only [Surface.α,Surface.γ,map_add,map_sub] at ha hg
  linear_combination (ha-hg)/2

end Parallel
end Patch

end Moving
end Heat.Flows
