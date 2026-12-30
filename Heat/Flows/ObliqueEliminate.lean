module

public import Heat.Flows.ObliqueRadial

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

variable {N : Relations}

local notation "z₀" => Heat.Weighted.Z
variable {G₀ : Labels → ℝ} {v q : Labels}

def high (k l : ℝ) (F G₀ : Labels → ℝ) (p : Labels) :=
  residual F G₀ p + gain k l p * F p

def middle (k l : ℝ) (F : Labels → ℝ) (p : Labels) :=
  4 * p 0 ^ 2 * (p 0 * step e₁ F p + F p - 2 * gain k l p * F p)

def low (k l : ℝ) (F : Labels → ℝ) (p : Labels) :=
  8 * p 0 ^ 4 * (gain k l p - 1) * F p

lemma NearHeat.cleared (h : NearHeat α k l F G₀ p) :
    denom α p ^ 3 * step e₂ (residual F G₀) p +
      (4*α*p 1*source α k l p - denom α p*gain k l p*(3*α*p 1^2 - p 0^2)) *
        carried α F p = 0 := by
  have he := h.at_point.basic
  rw [carried_height α h.at_point.first] at he
  rw [carried]
  linear_combination denom α p ^ 2 * h.law_derivative -
    2 * α * p 1 * denom α p * h.at_point.law + denom α p * source α k l p * he

set_option maxHeartbeats 600000 in
lemma NearHeat.polynomial (h : NearHeat α k l F G₀ p) :
    high k l (carried α F) (carried α G₀) p * denom α p ^ 2 +
    middle k l (carried α F) p * denom α p + low k l (carried α F) p = 0 := by
  have hf := h.at_point.first
  have he := h.cleared
  rw [residual_height hf h.at_point.second] at he
  rw [high,middle,low,residual,carried_second α hf,carried_radius α hf]
  simp only [carried,source,denom] at he ⊢
  linear_combination he

end Oblique
end Circular
end Transnormal
end Heat.Flows
