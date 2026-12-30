module

public import Heat.Flows.UnitNormalDrift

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

lemma alpha : h.surface.α = U.frame.α/U.H := by
  change U.A/U.H/2+U.frame.x/U.H = (U.A/2+2*(U.b*U.z)+U.frame.x)/U.H
  rw [h.bzero]
  ring

lemma gamma : h.surface.γ = U.frame.γ/U.H := by
  change U.A/U.H/2-U.frame.x/U.H = (U.A/2-U.frame.x)/U.H
  ring

lemma F : h.surface.F = U.frame.F := by
  change U.q/U.z + U.c = U.q/U.z+(U.c-U.h)
  rw [h.hh,sub_zero]

lemma sum : U.frame.α+U.frame.γ = U.A := by
  change U.A/2+2*(U.b*U.z)+U.frame.x+(U.A/2-U.frame.x) = _
  rw [h.bzero]
  ring

lemma diff : U.frame.α-U.frame.γ = 2*U.frame.x := by
  change U.A/2+2*(U.b*U.z)+U.frame.x-(U.A/2-U.frame.x) = _
  rw [h.bzero]
  ring

lemma tg : h.surface.P.T h.surface.g = 0 := by
  change U.T (U.A/U.H) = 0
  have he : U.T U.A = 0 := h.basic.tA
  rw [h.tangent_scale,he,zero_div]

lemma bracket (x : K) :
    h.surface.P.R (h.surface.P.T x) - h.surface.P.T (h.surface.P.R x) =
      2*h.surface.x*h.surface.P.T x := by
  change h.frameBase.R (U.T x) - U.T (h.frameBase.R x) = 2*(U.frame.x/U.H)*U.T x
  have hh : U.R (U.T x)-U.T (U.R x) = (U.frame.α-U.frame.γ)*U.T x := h.brackets.rt x
  rw [h.diff] at hh
  rw [h.normal,h.normal,h.tangent_scale,← sub_div,hh]
  ring

lemma rz : h.surface.P.R h.surface.z = -2*h.surface.α*h.surface.z := by
  have he : U.R U.z = -2*U.frame.α*U.z := h.basic.rz
  rw [h.alpha]
  change h.frameBase.R U.z = -2*(U.frame.α/U.H)*U.z
  rw [h.normal,he]
  ring

end Parallel
end Patch

end Moving
end Heat.Flows
