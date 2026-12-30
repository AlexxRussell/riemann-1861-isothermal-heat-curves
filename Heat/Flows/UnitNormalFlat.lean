module

public import Heat.Flows.UnitNormalCodazzi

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

lemma rf₀ :
    h.surface.P.R h.surface.F-h.surface.P.R h.surface.Y+h.surface.P.T h.surface.β -
      2*h.surface.x*(h.surface.F-h.surface.Y) = 0 := by
  have he := h.curvature.rf
  have hh : U.frame.h = 0 := h.hh
  rw [hh,h.diff] at he
  change U.R U.frame.F-U.R U.frame.Y-0*U.frame.γ+U.T U.frame.β-
    2*U.frame.x*(U.frame.F-U.frame.Y) = 0 at he
  rw [h.F]
  change h.frameBase.R U.frame.F-h.frameBase.R U.frame.Y+U.T (U.frame.β/U.H) -
    2*(U.frame.x/U.H)*(U.frame.F-U.frame.Y) = 0
  rw [h.normal,h.normal,h.tangent_scale]
  linear_combination U.H⁻¹*he

lemma rf : h.surface.P.R h.surface.F = -h.surface.P.D h.surface.g +
    4*h.surface.x*(h.surface.F-h.surface.Y)-4*h.surface.β*h.surface.V := by
  have he := h.rf₀
  have hy := h.ry
  have ht := h.tb
  simp only [Surface.α,Surface.γ,map_add,map_sub,half] at hy ht
  linear_combination he + hy - ht

theorem flat : h.surface.Flat :=
  ⟨h.nz,h.tg,h.bracket,h.rz,h.rg,h.rx,h.rb,h.ry,h.rv,h.db,h.tb,h.rf⟩

end Parallel
end Patch

end Moving
end Heat.Flows
