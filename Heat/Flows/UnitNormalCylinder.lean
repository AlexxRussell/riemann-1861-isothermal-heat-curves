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
def Cylindrical (p : Point) (ρ : ℝ) (o d : Point) (s : Scalar) :=
  ∃ R : Motion, R.t = o ∧ R.O *ᵥ Motion.north = d ∧
    (Support.radial o d).dist 0 ∘ R.act = Heat.Weighted.r ∧
    Circular.Forms (ball (R.rev.act p) ρ) (s ∘ R.act) (Polar.angle (R.rev.act p))

variable (h : LineChart (ball p ρ) r s A vertical W V)
    (ho : ∀ y ∈ ball p ρ, gradient r y ⬝ᵥ gradient s y = 0)
    (hf : Form (ball p ρ) r (.radial o d) F) (hd : d ⬝ᵥ d = 1) (hr : 0 < ρ)
include h ho hf hd hr

lemma cylinder (hu : Snapshot.System (ball p ρ) I r s u) :
    Cylindrical p ρ o d s := by
  obtain ⟨R,ht,hn,he⟩ := Motion.cylinder o hd
  refine ⟨R,ht,hn,he,?_⟩
  have hg := R.patch hd he hf.toDistanceLabel (hf.frame h ho)
  have hc := R.system (hf.system hu)
  rw [he,R.pull_ball] at hc
  exact hg.necessary (Polar.branch hr ((Polar.axis_iff hr).mp hg.positive)) hc (mem_ball hr)

lemma Cylindrical.realizes (hy : Cylindrical p ρ o d s) :
    ∃ u, Realizes (ball p ρ) ((Support.radial o d).dist 0) s u := by
  obtain ⟨R,_,_,he,hv⟩ := hy
  have hg := R.patch hd he hf.toDistanceLabel (hf.frame h ho)
  obtain ⟨v,hw⟩ := hv.realizes hg hr
  rw [← he] at hw
  exact ⟨_,R.restores (R.pull_ball p ρ) hw⟩

end Vertical
end Spatial

end Moving
end Heat.Flows
