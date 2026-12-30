module

public import Heat.Flows.CylindricalChoice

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

/-- Complete cylindrical converse for an analytic orthogonal second
coordinate on a ball. No coefficient functions or global descent
assumptions on the joint fibres are supplied as data. -/
theorem Patch.classification (h : Patch (ball o ρ) b) (hr : 0 < ρ)
    (hi : IsOpen I) (hn : I.Nonempty) :
    (∃ u, Snapshot.System (ball o ρ) I r b u) ↔ Forms (ball o ρ) b (Polar.angle o) := by
  constructor
  · rintro ⟨u,hu⟩
    exact h.necessary (Polar.branch hr ((Polar.axis_iff hr).mp h.positive)) hu (mem_ball hr)
  intro hf
  obtain ⟨v,hv⟩ := hf.realizes h hr
  exact ⟨v,(hv I hi hn).1⟩

theorem Patch.fibre_realization (h : Patch (ball o ρ) b) (hr : 0 < ρ) :
    (∃ v, RadialModes.Realizes (ball o ρ) r b v) ↔ Forms (ball o ρ) b (Polar.angle o) := by
  refine ⟨?_,fun hf => hf.realizes h hr⟩
  rintro ⟨v,hv⟩
  exact (h.classification hr isOpen_univ univ_nonempty).mp ⟨v,(hv univ isOpen_univ univ_nonempty).1⟩

end Circular
end Transnormal
end Heat.Flows
