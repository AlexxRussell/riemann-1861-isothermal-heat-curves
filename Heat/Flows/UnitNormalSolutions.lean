module

public import Heat.Flows.UnitNormalClassification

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

/-- Every relation lying between arcs and fibres gives the same
solutions. The axial change of variables in the cylindrical case
is a bijection on the space-time domain. -/
theorem solutions (hm : Models p ρ r s) (hi : IsOpen I) (hj : IsConnected I)
    (he : Six.Pencil.Fits (ball p ρ) r s E) :
    AllHeat p ρ r s I E ∧ ¬FiniteDimensional ℝ (Fields.space h.dom hi E) := by
  have hc := preconnected_ball p ρ
  have hn : (ball p ρ).Nonempty := ⟨p,mem_ball hr⟩
  rcases hm with ⟨d,F,hf,H,μ,η,ha,hs,hd,hk⟩|⟨o,F,hf,H,μ,η,ha,hs,hd,hk⟩|
    ⟨o,d,F,hf,hd,R,ht,hn,hh,hg⟩
  · have hp := fits hs.injOn (hf.fits he)
    rw [plane_eq] at hp
    exact ⟨Or.inl ⟨d,F,H,μ,η,hf,ha,hs,hd,hk,fun _ => Orthogonal.classification hk hc hi hp⟩,
      plane_dimension hk hn hi hj.nonempty hp⟩
  · have hp := fits hs.injOn (hf.fits he)
    rw [sphere_eq] at hp
    exact ⟨Or.inr (Or.inl ⟨o,F,H,μ,η,hf,ha,hs,hd,hk,
      fun _ => Orthogonal.classification hk hc hi hp⟩),sphere_dimension hk
      (fun _ hy => radius_pos (ne_of_mem_of_not_mem hy (outside hf))) hn hi hj.nonempty hp⟩
  have hD := R.pull_ball p ρ
  have ht' := R.fits hD (hf.fits he)
  rw [hh] at ht'
  have hP := R.patch hd hh hf.toDistanceLabel (hf.frame h ho)
  obtain ⟨hu,hv⟩ := hP.solutions hr hg hi hj ht'
  exact ⟨Or.inr (Or.inr ⟨o,d,F,R,hf,hd,ht,hn,hh,hu,fun _ => R.solves_iff h.dom hi hD⟩),
    R.infinite h.dom hD hP.dom hi hv⟩

end Vertical
end Spatial

end Moving
end Heat.Flows
