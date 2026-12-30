module

public import Heat.Flows.ObliqueFactors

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

namespace Placement

/-- Orthogonal projection to the vertical plane normal to the new axis,
with the origin shifted to that axis. -/
def project (R : Placement) (x : Point) : Point := ![R.z x,R.lat x,0]

lemma project_sq (R : Placement) (x : Point) :
    r (R.project x) ^ 2 = R.z x ^ 2 + R.lat x ^ 2 := r_sq _

lemma project_ball (R : Placement) (hx : x ∈ ball o ρ) :
    R.project x ∈ ball (R.project o) ρ := by
  refine ⟨hx.1,?_⟩
  have ht := hx.2
  simp only [mem_ofPred_eq,project,cons_val,Placement.z,altitude,lat,horizontal] at ht ⊢
  have he : (R.a*x 0+R.d*x 1-(R.a*o 0+R.d*o 1)) ^ 2 +
      (R.d*(x 0-o 0)-R.a*(x 1-o 1))^2 = (x 0-o 0)^2 + (x 1-o 1)^2 := by
    linear_combination ((x 0-o 0)^2 + (x 1-o 1)^2) * R.unit
  rw [show x 2 + R.t - (o 2 + R.t) = x 2 - o 2 by ring]
  linarith only [ht,he,sq_nonneg (R.d*(x 0-o 0)-R.a*(x 1-o 1))]

lemma clearance (hr : 0 < ρ) (h : ∀ x ∈ ball o ρ, R.off x) :
    ρ ≤ r (R.project o) := by
  by_contra! hn
  let x : Point := ![o 0 - R.a*R.lat o,o 1 - R.d*R.lat o,-R.t]
  have hx : x ∈ ball o ρ := by
    refine ⟨hr,?_⟩
    have hs := (sq_lt_sq₀ (show 0 ≤ r (R.project o) from Real.sqrt_nonneg _) hr.le).mpr hn
    rw [project_sq] at hs
    simp only [mem_ofPred_eq,x,cons_val,Placement.z,altitude] at hs ⊢
    refine lt_of_eq_of_lt ?_ hs
    linear_combination (R.lat o)^2 * R.unit
  have hl : R.lat x = 0 := by
    change R.a*(o 0 - R.a*R.lat o) + R.d*(o 1 - R.d*R.lat o) = 0
    unfold lat horizontal
    linear_combination -(R.a*o 0+R.d*o 1)*R.unit
  have hz : R.z x = 0 := by simp [Placement.z,altitude,x]
  exact (h x hx).elim (fun hf => hf hl) (fun hf => hf hz)

lemma project_branch (R : Placement) (hr : 0 < ρ) (hc : ρ ≤ r (R.project o)) :
    Polar.Branch (ball (R.project o) ρ) (Polar.angle (R.project o)) :=
  Polar.branch hr hc

end Placement

end Oblique
end Circular
end Transnormal
end Heat.Flows
