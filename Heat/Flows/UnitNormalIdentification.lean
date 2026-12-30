module

public import Heat.Flows.UnitNormalSolutions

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
variable {E' : Point → Point → Prop}

lemma circular_equiv (h : Circular.Patch (ball p ρ) s) (hr : 0 < ρ)
    (hf : Circular.Forms (ball p ρ) s (Polar.angle p))
    (hi : IsOpen I) (hj : IsConnected I)
    (he : Six.Pencil.Fits (ball p ρ) Heat.Weighted.r s E)
    (he' : Six.Pencil.Fits (ball p ρ) Heat.Weighted.r s E') :
    solves (ball p ρ) E I u ↔ solves (ball p ρ) E' I u := by
  rcases hf with ⟨H,μ,ν,η,ε,ha,hm,hd,hw,_⟩|⟨R,hd⟩
  · have hg := Polar.branch hr ((Polar.axis_iff hr).mp h.positive)
    have hc : Circular.Patch (ball p ρ) (H ∘ s) := ⟨(h.change ha hd).1,h.positive⟩
    have hk := hc.orthogonal (hw.split hg)
    exact (Orthogonal.classification hk (preconnected_ball _ _) hi (fits hm.injOn he)).trans
      (Orthogonal.classification hk (preconnected_ball _ _) hi (fits hm.injOn he')).symm
  exact ((hd.solutions h hr hi hj he).1 u).trans ((hd.solutions h hr hi hj he').1 u).symm

variable (h : LineChart (ball p ρ) r s A vertical W V)
    (ho : ∀ y ∈ ball p ρ, gradient r y ⬝ᵥ gradient s y = 0) (hr : 0 < ρ)
include h ho hr

theorem equivalent (hm : Models p ρ r s) (hi : IsOpen I) (hj : IsConnected I)
    (he : Six.Pencil.Fits (ball p ρ) r s E) (he' : Six.Pencil.Fits (ball p ρ) r s E') :
    solves (ball p ρ) E I u ↔ solves (ball p ρ) E' I u := by
  have hc := preconnected_ball p ρ
  rcases hm with ⟨d,F,hf,H,μ,η,ha,hs,hd,hk⟩|⟨o,F,hf,H,μ,η,ha,hs,hd,hk⟩|
    ⟨o,d,F,hf,hd,R,ht,hn,hh,hg⟩
  · have hp := fits hs.injOn (hf.fits he)
    have hp' := fits hs.injOn (hf.fits he')
    rw [plane_eq] at hp hp'
    exact (Orthogonal.classification hk hc hi hp).trans (Orthogonal.classification hk hc hi hp').symm
  · have hp := fits hs.injOn (hf.fits he)
    have hp' := fits hs.injOn (hf.fits he')
    rw [sphere_eq] at hp hp'
    exact (Orthogonal.classification hk hc hi hp).trans (Orthogonal.classification hk hc hi hp').symm
  have hD := R.pull_ball p ρ
  have h₁ := R.fits hD (hf.fits he)
  have h₂ := R.fits hD (hf.fits he')
  rw [hh] at h₁ h₂
  have hP := R.patch hd hh hf.toDistanceLabel (hf.frame h ho)
  rw [R.solves_iff h.dom hi hD,R.solves_iff (E := E') h.dom hi hD]
  exact circular_equiv hP hr hg hi hj h₁ h₂

end Vertical
end Spatial

end Moving
end Heat.Flows
