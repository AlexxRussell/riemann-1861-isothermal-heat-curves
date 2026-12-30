module

public import Heat.Flows.UnitNormalIdentification

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

namespace Spatial
open Heat.Helmholtz Transnormal
open scoped ContDiff

variable {B U : Set Point} {r s f : Scalar} {x y : Point}
    {A : Labels → Point} {W V : Labels → Labels}

variable {I : Set ℝ} {u : ℝ → Scalar}

variable {a : Support} {F : ℝ → ℝ}

open Quadratic (Motion basicOnFibres)
open Transnormal.Surface FiniteHeat Transnormal.RadialModes

variable {p o d : Point} {ρ : ℝ} {E : Point → Point → Prop}

namespace Vertical
variable (h : LineChart (ball p ρ) r s A vertical W V)
    (ho : ∀ y ∈ ball p ρ, gradient r y ⬝ᵥ gradient s y = 0) (hr : 0 < ρ)
include h ho hr

/-- Every arc solution agrees on whole fibres, including solutions
which fail to span and arbitrary open time domains. -/
theorem coincide (hm : Models p ρ r s) (hi : IsOpen I) (hu : ClassicalOn (ball p ρ) I u) :
    (∀ t ∈ I, basicOnArcs r s (ball p ρ) (u t)) ↔
      ∀ t ∈ I, basicOnFibres r s (ball p ρ) (u t) := by
  refine ⟨fun hv t ht => ?_,fun hv t ht => on_components (hv _ ht)⟩
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp hi t ht
  have h₁ : solves (ball p ρ) (arcs (ball p ρ) r s) (Metric.ball t δ) u :=
    ⟨⟨fun _ hq => hu.heat _ (hs hq),fun _ hq => hu.field _ (hs hq),
      fun _ hq => hu.grad _ (hs hq),fun _ hq => hu.lap _ (hs hq)⟩,
      fun _ hq => arcs_iff.mpr (hv _ (hs hq))⟩
  have hj : IsConnected (Metric.ball t δ) :=
    ⟨⟨_,Metric.mem_ball_self hδ⟩,(convex_ball t δ).isPreconnected⟩
  exact ((equivalent h ho hr hm Metric.isOpen_ball hj Six.Pencil.Fits.arc
    Six.Pencil.Fits.full).mp h₁).2 _ (Metric.mem_ball_self hδ)

end Vertical
end Spatial

end Moving
end Heat.Flows
