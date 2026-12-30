module

public import Heat.Flows.UnitNormalPlane
public import Heat.Flows.UnitNormalSphere
public import Heat.Flows.UnitNormalCylinder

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
/-- Global normal forms after a one-variable analytic relabelling of the
normal coordinate. The cylindrical class includes the two alternatives
in Circular.Forms. -/
def Models (p : Point) (ρ : ℝ) (r s : Scalar) :=
  (∃ d F, Form (ball p ρ) r (.plane d) F ∧ Planar (ball p ρ) d s) ∨
  (∃ o F, Form (ball p ρ) r (.radial o 0) F ∧ Spherical (ball p ρ) o s) ∨
  (∃ o d F, Form (ball p ρ) r (.radial o d) F ∧ d ⬝ᵥ d = 1 ∧ Cylindrical p ρ o d s)

variable (h : LineChart (ball p ρ) r s A vertical W V)
    (ho : ∀ y ∈ ball p ρ, gradient r y ⬝ᵥ gradient s y = 0) (hr : 0 < ρ)
include h ho hr

theorem models (hu : Snapshot.System (ball p ρ) I r s u)
    (hx : x ∈ ball p ρ) (hm : Depends r (speed r) x) :
    Models p ρ r s := by
  obtain ⟨a,F,hf⟩ := form h rfl hu ho hx hm
  cases a with
  | plane d => exact Or.inl ⟨d,F,hf,plane h ho hf hu hx⟩
  | radial o d =>
    rcases (show AxisDir d from hf.valid) with rfl|hd
    · exact Or.inr (Or.inl ⟨o,F,hf,sphere h ho hf hu hx⟩)
    exact Or.inr (Or.inr ⟨o,d,F,hf,hd,cylinder h ho hf hd hr hu⟩)

end Vertical
end Spatial

end Moving
end Heat.Flows
