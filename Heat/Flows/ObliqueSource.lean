module

public import Heat.Flows.ObliqueJetLaw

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

lemma gain_analytic (k l : ℝ) (p : Labels) : AnalyticAt ℝ (gain k l) p :=
  analyticAt_const.sub (analyticAt_const.mul ((coord 0 p).pow 2))

lemma step_constant (v p : Labels) (s : ℝ) : step v (fun _ => s) p = 0 := by simp [step]

lemma gain_height (k l : ℝ) (p : Labels) : step e₂ (gain k l) p = 0 := by
  have hc : AnalyticAt ℝ (fun _ : Labels => l) p := analyticAt_const
  have hs : AnalyticAt ℝ (fun q : Labels => q 0 ^ 2) p := (coord 0 p).pow 2
  have hh : AnalyticAt ℝ (fun q : Labels => l * q 0 ^ 2) p := hc.mul hs
  unfold gain
  rw [step_sub e₂ (show AnalyticAt ℝ (fun _ : Labels => k) p from analyticAt_const) hh,
    step_mul e₂ hc hs,square e₂ (coord 0 p),step_pick,step_constant,step_constant]
  simp [e₂]

lemma source_analytic (α k l : ℝ) (p : Labels) : AnalyticAt ℝ (source α k l) p :=
  ((coord 1 p).mul (gain_analytic k l p)).mul
    ((analyticAt_const.mul ((coord 1 p).pow 2)).sub ((coord 0 p).pow 2))

lemma source_height (α k l : ℝ) (p : Labels) :
    step e₂ (source α k l) p = gain k l p * (3*α*p 1 ^ 2 - p 0 ^ 2) := by
  have hc : AnalyticAt ℝ (fun _ : Labels => α) p := analyticAt_const
  have ht (i : Fin 2) : AnalyticAt ℝ (fun q : Labels => q i ^ 2) p := (coord i p).pow 2
  have hs : AnalyticAt ℝ (fun q : Labels => α * q 1 ^ 2) p := hc.mul (ht 1)
  have hh : AnalyticAt ℝ (fun q : Labels => α * q 1 ^ 2 - q 0 ^ 2) p := hs.sub (ht 0)
  have hv : AnalyticAt ℝ (fun q : Labels => q 1 * gain k l q) p :=
    (coord 1 p).mul (gain_analytic k l p)
  unfold source
  rw [step_mul e₂ hv hh,step_mul e₂ (coord 1 p) (gain_analytic k l p),step_sub e₂ hs (ht 0),
    step_mul e₂ hc (ht 1),gain_height,step_constant,square e₂ (coord 1 p),square e₂ (coord 0 p),
    step_pick,step_pick]
  simp only [e₂,cons_val]
  ring

end Oblique
end Circular
end Transnormal
end Heat.Flows
