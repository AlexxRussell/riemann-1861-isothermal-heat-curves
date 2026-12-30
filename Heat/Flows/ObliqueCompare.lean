module

public import Heat.Flows.ObliqueQuadratic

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

lemma NearHeat.compare (h : NearHeat α k l F G₀ p) (ha : α ≠ 0) :
    high k l (carried α F) (carried α G₀) p = 0 ∧
    middle k l (carried α F) p = 0 ∧ low k l (carried α F) p = 0 := by
  obtain ⟨hf,hg⟩ := h.frozen
  obtain ⟨h₁,h₂,h₃⟩ := hf.coefficients hg k l
  have hn : step e₂ (denom α) p ≠ 0 := by
    rw [denom_step]
    simp [e₂,ha,h.at_point.label]
  exact h₁.compare h₂ h₃ (denom_analytic α p) hn (h.near.mono fun _ hu => hu.polynomial)

lemma NearHeat.unit_gain (h : NearHeat α k l F G₀ p) (ha : α ≠ 0) : gain k l p = 1 := by
  have he := (h.compare ha).2.2
  have hn := mul_ne_zero (show (8 : ℝ) ≠ 0 by norm_num) (pow_ne_zero 4 h.at_point.radius)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    h.at_point.active)).resolve_left hn)

lemma NearHeat.constants (h : NearHeat α k l F G₀ p) (ha : α ≠ 0) : k = 1 ∧ l = 0 := by
  have he : gain k l =ᶠ[𝓝 p] fun _ => 1 := h.near.mono fun _ hu => hu.unit_gain ha
  have hc : AnalyticAt ℝ (fun _ : Labels => l) p := analyticAt_const
  have hs : AnalyticAt ℝ (fun q : Labels => q 0 ^ 2) p := (coord 0 p).pow 2
  have hh : AnalyticAt ℝ (fun q : Labels => l * q 0 ^ 2) p := hc.mul hs
  have hd := step_eq e₁ he
  unfold gain at hd
  rw [step_sub e₁ (show AnalyticAt ℝ (fun _ : Labels => k) p from analyticAt_const) hh,
    step_mul e₁ hc hs,square e₁ (coord 0 p),step_pick,step_constant,step_constant,step_constant] at hd
  have hl : l = 0 := by simpa [e₁,h.at_point.radius] using hd
  exact ⟨by simpa [gain,hl] using h.unit_gain ha,hl⟩

end Oblique
end Circular
end Transnormal
end Heat.Flows
