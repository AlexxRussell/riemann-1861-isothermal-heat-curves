module

public import Heat.Flows.ObliqueChart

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

lemma mixed (hf : AnalyticAt ℝ F p) :
    step e₂ (step e₁ F) p = step e₁ (step e₂ F) p := by
  rw [step_second _ _ hf,step_second _ _ hf]
  exact (hf.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq _ _

lemma chain (v : Labels) (hg : AnalyticAt ℝ c (F p)) (hf : AnalyticAt ℝ F p) :
    step v (fun z => c (F z)) p = deriv c (F p) * step v F p := by
  exact DFunLike.congr_fun
    (hg.differentiableAt.hasDerivAt.comp_hasFDerivAt p hf.differentiableAt.hasFDerivAt).fderiv v

lemma square (v : Labels) (hf : AnalyticAt ℝ F p) :
    step v (fun z => F z^2) p = 2 * F p * step v F p := by
  simp only [sq,step_mul v hf hf]
  ring

lemma Local.first (h : Local N F p) (v : Labels) :
    2 * step e₁ F p * step v (step e₁ F) p =
      N.p (F p) * (2 * step e₂ F p * step v (step e₂ F) p) +
        step e₂ F p ^ 2 * (deriv N.p (F p) * step v F p) + deriv N.t (F p) * step v F p := by
  have hf := h.analytic
  have hp := h.smooth.1
  have ht := h.smooth.2.1
  have he : (fun z => step e₁ F z ^ 2) =ᶠ[𝓝 p]
      fun z => N.p (F z) * step e₂ F z ^ 2 + N.t (F z) :=
    h.eqs.mono fun _ hz => hz.squared
  have hh := step_eq v he
  have h₁ : AnalyticAt ℝ (fun z => N.p (F z)) p := hp.comp hf
  have h₂ : AnalyticAt ℝ (fun z => step e₂ F z ^ 2) p := (step_analytic hf e₂).pow 2
  have h₃ : AnalyticAt ℝ (fun z => N.t (F z)) p := ht.comp hf
  rw [square v (step_analytic hf e₁),step_add v (show AnalyticAt ℝ
    (fun z => N.p (F z) * step e₂ F z ^ 2) p from h₁.mul h₂) h₃,step_mul v h₁ h₂,
    square v (step_analytic hf e₂),chain v hp hf,chain v ht hf] at hh
  exact hh

end Oblique
end Circular
end Transnormal
end Heat.Flows
