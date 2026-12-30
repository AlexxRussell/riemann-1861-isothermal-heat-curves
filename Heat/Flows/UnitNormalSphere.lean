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
def Spherical (B : Set Point) (o : Point) (s : Scalar) :=
  ∃ (H : ℝ → ℝ) (μ η : ℝ), AnalyticOnNhd ℝ H (s '' B) ∧ StrictMonoOn H (s '' B) ∧
    (∀ t ∈ s '' B, 0 < deriv H t) ∧ Sphere B (radius o) (H ∘ s) μ η

lemma sphere_eq (o : Point) : (Support.radial o 0).dist 0 = radius o := by
  funext y
  simp [Support.dist,proj,radius]

lemma outside (hf : Form B r (.radial o 0) F) : o ∉ B := by
  intro h
  exact hf.regular _ h (by simp [Support.field,proj])

lemma sphere (h : LineChart B r s A vertical W V)
    (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
    (hf : Form B r (.radial o 0) F) (hu : Snapshot.System B I r s u) (hx : x ∈ B) :
    Spherical B o s := by
  have hc := hf.system hu
  have hg := hf.frame h ho
  rw [sphere_eq] at hc hg
  apply Transnormal.Surface.sphere hc hx (outside hf) h.second _ hg.varies
  intro y hy
  rw [← radius_gradient (ne_of_mem_of_not_mem hy (outside hf)),smul_dotProduct,
    hg.perpendicular _ hy,smul_zero]

lemma Spherical.realizes (h : Spherical B o s) (hc : IsPreconnected B) (hn : o ∉ B)
    (hs : Snapshot.Chart B (radius o) s) :
    ∃ u, Realizes B (radius o) s u := by
  obtain ⟨H,μ,η,_,_,_,he⟩ := h
  obtain ⟨u,hu⟩ := RadialModes.sphere he hc (fun _ hy => radius_pos (ne_of_mem_of_not_mem hy hn))
  exact ⟨u,pullback hs hu⟩

end Vertical
end Spatial

end Moving
end Heat.Flows
