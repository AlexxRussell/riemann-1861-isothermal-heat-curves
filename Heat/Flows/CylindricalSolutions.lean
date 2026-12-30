module

public import Heat.Flows.CylindricalTheorem

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

variable {θ : Scalar} {μ ν η ε : ℝ}
local notation "z₀" => Heat.Weighted.Z

variable {P Q : Labels → ℝ} {H : ℝ → ℝ} {o : Point} {ρ : ℝ}
open Heat.Helmholtz.Fiber.Envelope

def AllHeat (B : Set Point) (b : Scalar) (o : Point) (I : Set ℝ) (E : Point → Point → Prop) :=
  (∃ (H : ℝ → ℝ) (μ ν η ε : ℝ), AnalyticOnNhd ℝ H (b '' B) ∧ StrictMonoOn H (b '' B) ∧
    (∀ s ∈ b '' B, 0 < deriv H s) ∧ Form B (H ∘ b) (Polar.angle o) μ ν η ε ∧ ν*η = μ*ε ∧
      ∀ v, solves B E I v ↔ Solutions B I r (H ∘ b) (fun s => 1/s)
        (fun s => μ/s^2 + ν) (fun s => η/s^2 + ε) v) ∨
  (∃ R : Oblique.Placement, Oblique.Direction B b R ∧
    ∀ v, solves B E I v ↔ Crossed.Solutions B I r (R.angle o) v)

/-- All heat solutions, simultaneously for connected arcs, complete fibres
and every intermediate equivalence relation. -/
theorem Patch.solutions (h : Patch (ball o ρ) b) (hr : 0 < ρ)
    (hf : Forms (ball o ρ) b (Polar.angle o)) (hi : IsOpen I) (hj : IsConnected I)
    (he : Six.Pencil.Fits (ball o ρ) r b E) :
    AllHeat (ball o ρ) b o I E ∧
      ¬FiniteDimensional ℝ (Fields.space h.dom hi E) := by
  rcases hf with ⟨H,μ,ν,η,ε,ha,hm,hd,hw,hv⟩|⟨R,hd⟩
  · have hg := Polar.branch hr ((Polar.axis_iff hr).mp h.positive)
    have hc : Patch (ball o ρ) (H ∘ b) := ⟨(h.change ha hd).1,h.positive⟩
    have hk := hc.orthogonal (hw.split hg)
    have hp := Surface.fits hm.injOn he
    exact ⟨Or.inl ⟨H,μ,ν,η,ε,ha,hm,hd,hw,hv,fun _ =>
        Orthogonal.classification hk (preconnected_ball _ _) hi hp⟩,
      RadialModes.cylinder_dimension hk h.positive ⟨_,mem_ball hr⟩ hi hj.nonempty hp⟩
  obtain ⟨hu,hv⟩ := hd.solutions h hr hi hj he
  exact ⟨Or.inr ⟨R,hd,hu⟩,hv⟩

end Circular
end Transnormal
end Heat.Flows
