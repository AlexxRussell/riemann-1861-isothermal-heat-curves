module

public import Heat.Flows.UnitNormalExists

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
def PlaneHeat (B : Set Point) (r s : Scalar) (I : Set ℝ) (E : Point → Point → Prop) :=
  ∃ (d : Point) (F H : ℝ → ℝ) (μ η : ℝ), Form B r (.plane d) F ∧
    AnalyticOnNhd ℝ H (s '' B) ∧ StrictMonoOn H (s '' B) ∧ (∀ t ∈ s '' B, 0 < deriv H t) ∧
    Plane B (height d) (H ∘ s) μ η ∧
    ∀ v, solves B E I v ↔ Solutions B I (height d) (H ∘ s)
      (fun _ => 0) (fun _ => μ) (fun _ => η) v

def SphereHeat (B : Set Point) (r s : Scalar) (I : Set ℝ) (E : Point → Point → Prop) :=
  ∃ (o : Point) (F H : ℝ → ℝ) (μ η : ℝ), Form B r (.radial o 0) F ∧
    AnalyticOnNhd ℝ H (s '' B) ∧ StrictMonoOn H (s '' B) ∧ (∀ t ∈ s '' B, 0 < deriv H t) ∧
    Sphere B (radius o) (H ∘ s) μ η ∧
    ∀ v, solves B E I v ↔ Solutions B I (radius o) (H ∘ s)
      (fun t => 2/t) (fun t => μ/t^2) (fun t => η/t^2) v

def CylinderHeat (p : Point) (ρ : ℝ) (r s : Scalar) (I : Set ℝ) (E : Point → Point → Prop) :=
  ∃ (o d : Point) (F : ℝ → ℝ) (R : Motion), Form (ball p ρ) r (.radial o d) F ∧
    d ⬝ᵥ d = 1 ∧ R.t = o ∧ R.O *ᵥ Motion.north = d ∧
    (Support.radial o d).dist 0 ∘ R.act = Heat.Weighted.r ∧
    Circular.AllHeat (ball (R.rev.act p) ρ) (s ∘ R.act) (R.rev.act p) I (R.relation E) ∧
    ∀ v, solves (ball p ρ) E I v ↔
      solves (ball (R.rev.act p) ρ) (R.relation E) I (fun t => v t ∘ R.act)

def AllHeat (p : Point) (ρ : ℝ) (r s : Scalar) (I : Set ℝ) (E : Point → Point → Prop) :=
  PlaneHeat (ball p ρ) r s I E ∨ SphereHeat (ball p ρ) r s I E ∨ CylinderHeat p ρ r s I E

end Vertical
end Spatial

end Moving
end Heat.Flows
