module

public import Heat.Flows.ObliqueLaw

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

lemma carried_radius (α : ℝ) (hf : AnalyticAt ℝ F p) :
    step e₁ (carried α F) p =
    denom α p * step e₁ (step e₂ F) p + 2 * (p 0 * step e₂ F p) := by
  unfold carried
  rw [step_mul e₁ (denom_analytic α p) (step_analytic hf e₂),denom_step]
  simp only [e₁,cons_val]
  ring

lemma carried_second (α : ℝ) (hf : AnalyticAt ℝ F p) :
    step e₁ (step e₁ (carried α F)) p =
    denom α p * step e₁ (step e₁ (step e₂ F)) p + 4 * p 0 * step e₁ (step e₂ F) p +
    2 * step e₂ F p := by
  have hx := step_analytic hf e₂
  have hy := step_analytic hx e₁
  have he : step e₁ (carried α F) =ᶠ[𝓝 p] (fun q =>
    denom α q * step e₁ (step e₂ F) q + 2 * (q 0 * step e₂ F q)) :=
    hf.eventually_analyticAt.mono fun _ hu => carried_radius α hu
  have ha : AnalyticAt ℝ (fun q => denom α q * step e₁ (step e₂ F) q) p :=
    (denom_analytic α p).mul hy
  have hb : AnalyticAt ℝ (fun _ : Labels => (2 : ℝ)) p := analyticAt_const
  have hc : AnalyticAt ℝ (fun q : Labels => q 0 * step e₂ F q) p := (coord 0 p).mul hx
  have hd : AnalyticAt ℝ (fun q : Labels => 2 * (q 0 * step e₂ F q)) p := hb.mul hc
  rw [step_eq e₁ he,step_add e₁ ha hd,step_mul e₁ (denom_analytic α p) hy,step_mul e₁ hb hc,
    step_mul e₁ (coord 0 p) hx,step_constant,step_pick,denom_step]
  simp only [e₁,cons_val]
  ring

end Oblique
end Circular
end Transnormal
end Heat.Flows
