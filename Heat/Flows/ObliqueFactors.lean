module

public import Heat.Flows.ObliqueDescent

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

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {R : Placement} {o : Point}
open Heat.Helmholtz.Fiber.Envelope

/-- Homogeneous direction of the transverse coordinate. This formulation works
through both zero sets, so no branch of a quotient has been selected. -/
structure Direction (B : Set Point) (b : Scalar) (R : Placement) : Prop where
  away : ∀ x ∈ B, R.off x
  sine : ∃ P : ℝ → ℝ, AnalyticOnNhd ℝ P (b '' B) ∧ ∀ y ∈ B, R.sine y = P (b y)
  cosine : ∃ Q : ℝ → ℝ, AnalyticOnNhd ℝ Q (b '' B) ∧ ∀ y ∈ B, R.cosine y = Q (b y)

theorem Drift.global_direction (h : Drift B b C D) (hg : Polar.Branch B θ)
    (hu : Snapshot.System B I r b u) (hx : x ∈ B) (hd : step e₁ C (pair r b x) ≠ 0) :
    ∃ R : Placement, Direction B b R := by
  obtain ⟨y,R,H,hy,hn,ha,he⟩ := h.direction hg hu hx hd
  have ht := continue_alignment h.toPatch hu.conn hy ha he
  have ho (z) (hz : z ∈ B) : R.off z := by
    by_cases hl : R.lat z = 0
    · exact Or.inr (avoid h.toPatch hz ht hl)
    exact Or.inl hl
  obtain ⟨hs,hc⟩ := local_descent h.toPatch hy hn ha he
  exact ⟨R,ho,propagate_factor h.toPatch hu.conn hy
    (fun _ hz => Placement.sine_analytic (h.positive _ hz) (ho _ hz)) hs,
    propagate_factor h.toPatch hu.conn hy
    (fun _ hz => Placement.cosine_analytic (h.positive _ hz) (ho _ hz)) hc⟩

end Oblique
end Circular
end Transnormal
end Heat.Flows
