module

public import Heat.Flows.UnitNormalRealizes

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
def Planar (B : Set Point) (d : Point) (s : Scalar) :=
  ∃ (H : ℝ → ℝ) (μ η : ℝ), AnalyticOnNhd ℝ H (s '' B) ∧ StrictMonoOn H (s '' B) ∧
    (∀ t ∈ s '' B, 0 < deriv H t) ∧ Plane B (height d) (H ∘ s) μ η

lemma plane_eq (d : Point) : (Support.plane d).dist 0 = height d := by
  funext y
  simp [Support.dist,height]

lemma plane (h : LineChart B r s A vertical W V)
    (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
    (hf : Form B r (.plane d) F) (hu : Snapshot.System B I r s u) (hx : x ∈ B) :
    Planar B d s := by
  have hc := hf.system hu
  have hg := hf.frame h ho
  rw [plane_eq] at hc hg
  apply Transnormal.Surface.plane hc hx hf.valid h.second _ hg.varies
  intro y hy
  rw [← height_gradient d y]
  exact hg.perpendicular _ hy

lemma Planar.realizes (h : Planar B d s) (hc : IsPreconnected B)
    (hs : Snapshot.Chart B (height d) s) :
    ∃ u, Realizes B (height d) s u := by
  obtain ⟨H,μ,η,_,_,_,he⟩ := h
  obtain ⟨u,hu⟩ := RadialModes.plane he hc
  exact ⟨u,pullback hs hu⟩

end Vertical
end Spatial

end Moving
end Heat.Flows
