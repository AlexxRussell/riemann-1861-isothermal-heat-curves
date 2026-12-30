module

public import Heat.Flows.CylindricalExtend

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

def SeparableForm (B : Set Point) (b θ : Scalar) :=
  ∃ (H : ℝ → ℝ) (μ ν η ε : ℝ), AnalyticOnNhd ℝ H (b '' B) ∧ StrictMonoOn H (b '' B) ∧
    (∀ s ∈ b '' B, 0 < deriv H s) ∧ Form B (H ∘ b) θ μ ν η ε ∧ ν*η = μ*ε

theorem FlatLaw.form (hs : FlatLaw B b) (h : Patch B b) (hg : Polar.Branch B θ)
    (hu : Snapshot.System B I r b u) (hx : x ∈ B) : SeparableForm B b θ := by
  obtain ⟨H,ha,hi,hd,hk,U,ht,ho,hp,hy,hl⟩ := hs.relabel h hu hx
  obtain ⟨μ,ν,η,ε,hv⟩ := (Oblique.patch hk ho ht).split hp hl hy
  have hf := hv.extend hk hu.conn ho hy ht
  exact ⟨H,μ,ν,η,ε,ha,hi,hd,hf.normal hk hg hu.conn hx,hf.compatible hk hg hx⟩

end Circular
end Transnormal
end Heat.Flows
