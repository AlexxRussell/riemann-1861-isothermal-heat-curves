module

public import Heat.Flows.UnitNormalEvolution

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

lemma ry : h.surface.P.R h.surface.Y + h.surface.P.D h.surface.α =
    -2*h.surface.β*h.surface.V := by
  have he : U.R U.frame.Y + U.D U.frame.α = -2*U.frame.β*U.frame.V := h.curvature.comm
  rw [h.alpha]
  change h.frameBase.R U.frame.Y + U.D (U.frame.α/U.H) = -2*(U.frame.β/U.H)*U.frame.V
  rw [h.normal,h.side_scale,← add_div,he]
  ring

lemma rv : h.surface.P.R h.surface.V = 2*h.surface.x*h.surface.V -
    h.surface.P.T h.surface.α := by
  have he := h.bracket h.surface.z
  have ht : h.surface.P.T h.surface.z = 2*h.surface.V*h.surface.z := h.basic.tz
  simp only [ht,h.rz,Derivation.leibniz,smul_eq_mul,map_neg,d_two] at he
  have hn : h.surface.z ≠ 0 := h.nz
  apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hn)
  linear_combination he

lemma db : h.surface.P.D h.surface.β = h.surface.P.T h.surface.α -
    2*h.surface.x*h.surface.V - 2*h.surface.β*(h.surface.F-h.surface.Y) := by
  have he := h.curvature.db
  have hh : U.frame.h = 0 := h.hh
  rw [hh,h.diff] at he
  change U.D U.frame.β = U.T U.frame.α + _ - _ - _ at he
  rw [h.alpha,h.F]
  change U.D (U.frame.β/U.H) = U.T (U.frame.α/U.H) -
    2*(U.frame.x/U.H)*U.frame.V - 2*(U.frame.β/U.H)*(U.frame.F-U.frame.Y)
  rw [h.side_scale,h.tangent_scale,he]
  ring

lemma tb : h.surface.P.T h.surface.β = h.surface.P.D h.surface.γ -
    2*h.surface.x*(h.surface.F-h.surface.Y)+2*h.surface.β*h.surface.V := by
  have he := h.curvature.tb
  have hh : U.frame.h = 0 := h.hh
  rw [hh,h.diff] at he
  change U.T U.frame.β = U.D U.frame.γ - _ - _ + _ at he
  rw [h.gamma,h.F]
  change U.T (U.frame.β/U.H) = U.D (U.frame.γ/U.H) -
    2*(U.frame.x/U.H)*(U.frame.F-U.frame.Y)+2*(U.frame.β/U.H)*U.frame.V
  rw [h.tangent_scale,h.side_scale,he]
  ring

end Parallel
end Patch

end Moving
end Heat.Flows
