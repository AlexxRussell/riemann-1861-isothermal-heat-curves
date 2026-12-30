module

public import Heat.Flows.ObliqueExistence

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

variable (h : Direction (ball o ρ) b R) (ha : Patch (ball o ρ) b) (hr : 0 < ρ)
include h ha hr

theorem Direction.solutions (hi : IsOpen I) (hj : IsConnected I)
    (he : Six.Pencil.Fits (ball o ρ) r b E) :
    (∀ u, solves (ball o ρ) E I u ↔ Crossed.Solutions (ball o ρ) I r (R.angle o) u) ∧
    ¬FiniteDimensional ℝ (Fields.space ha.dom hi E) := by
  have hc := h.chart ha hr
  have hh := h.fits ha hr he
  have hb : IsConnected (ball o ρ) := ⟨⟨o,mem_ball hr⟩,preconnected_ball _ _⟩
  refine ⟨fun _ => Crossed.classification hc hb ha.positive hi hj hh,?_⟩
  apply Transnormal.infinite (κ := 1) hc ha.unit _ zero_le_one hb.nonempty hi hj.nonempty hh
  intro y hy
  rw [Polar.lap_radius (ha.positive _ hy),mul_one_div_cancel (ha.positive _ hy).ne']

omit h ha in
theorem Drift.classification (hs : Drift (ball o ρ) b C D) (hx : x ∈ ball o ρ)
    (hd : step e₁ C (pair r b x) ≠ 0) (hi : IsOpen I) (hn : I.Nonempty) :
    (∃ u, Snapshot.System (ball o ρ) I r b u) ↔
    ∃ R : Placement, ρ ≤ r (R.project o) ∧ Direction (ball o ρ) b R := by
  constructor
  · rintro ⟨u,hu⟩
    have hg := Polar.branch hr ((Polar.axis_iff hr).mp hs.positive)
    obtain ⟨S,hw⟩ := hs.global_direction hg hu hx hd
    exact ⟨S,Placement.clearance hr hw.away,hw⟩
  rintro ⟨S,_,hw⟩
  exact ⟨_,(hw.realizes hs.toPatch hr I hi hn).1⟩

end Oblique
end Circular
end Transnormal
end Heat.Flows
