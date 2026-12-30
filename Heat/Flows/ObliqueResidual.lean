module

public import Heat.Flows.ObliqueSource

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

lemma residual_analytic (hf : AnalyticAt ℝ F p) (hg : AnalyticAt ℝ G₀ p) :
    AnalyticAt ℝ (residual F G₀) p :=
  let hx := step_analytic hf e₁
  (((coord 0 p).pow 2).mul (hg.sub (step_analytic hx e₁))).sub ((coord 0 p).mul hx)

lemma mixed_twice (hf : AnalyticAt ℝ F p) :
    step e₂ (step e₁ (step e₁ F)) p = step e₁ (step e₁ (step e₂ F)) p := by
  rw [mixed (step_analytic hf e₁)]
  exact step_eq e₁ (hf.eventually_analyticAt.mono fun _ ha => mixed ha)

lemma residual_height (hf : AnalyticAt ℝ F p) (hg : AnalyticAt ℝ G₀ p) :
    step e₂ (residual F G₀) p =
      p 0 ^ 2 * (step e₂ G₀ p - step e₁ (step e₁ (step e₂ F)) p) -
        p 0 * step e₁ (step e₂ F) p := by
  have hx := step_analytic hf e₁
  have hs : AnalyticAt ℝ (fun q : Labels => q 0 ^ 2) p := (coord 0 p).pow 2
  have ht : AnalyticAt ℝ (fun q => G₀ q - step e₁ (step e₁ F) q) p :=
    hg.sub (step_analytic hx e₁)
  have ha : AnalyticAt ℝ (fun q => q 0 ^ 2 * (G₀ q - step e₁ (step e₁ F) q)) p := hs.mul ht
  have hb : AnalyticAt ℝ (fun q : Labels => q 0 * step e₁ F q) p := (coord 0 p).mul hx
  unfold residual
  rw [step_sub e₂ ha hb,step_mul e₂ hs ht,step_mul e₂ (coord 0 p) hx,
    step_sub e₂ hg (step_analytic hx e₁),square e₂ (coord 0 p),step_pick,mixed_twice hf,mixed hf]
  simp [e₂]

end Oblique
end Circular
end Transnormal
end Heat.Flows
