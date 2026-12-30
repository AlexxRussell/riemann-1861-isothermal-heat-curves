module

public import Heat.Flows.ObliqueCurrent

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

def flux (N : Relations) (F : Labels → ℝ) (q : Labels) :=
  deriv N.p (F q) * step e₂ F q ^ 2 + N.offset (F q)

lemma Local.flux_analytic (h : Local N F p) : AnalyticAt ℝ (flux N F) p :=
  ((h.smooth.1.deriv.comp h.analytic).mul ((step_analytic h.analytic e₂).pow 2)).add
    (h.smooth.offset_analytic.comp h.analytic)

lemma Local.flux_derivative (h : Local N F p) :
    step e₂ (flux N F) p = step e₂ F p *
      (deriv (deriv N.p) (F p) * step e₂ F p ^ 2 +
        2 * deriv N.p (F p) * N.l (F p) + deriv N.offset (F p)) := by
  have hf := h.analytic
  have hp := h.smooth.1.deriv
  have hw := h.smooth.offset_analytic
  have hy := step_analytic hf e₂
  have hi : AnalyticAt ℝ (fun z => deriv N.p (F z)) p := hp.comp hf
  have hj : AnalyticAt ℝ (fun z => step e₂ F z ^ 2) p := hy.pow 2
  have hk : AnalyticAt ℝ (fun z => N.offset (F z)) p := hw.comp hf
  have hh : AnalyticAt ℝ (fun z => deriv N.p (F z) * step e₂ F z ^ 2) p := hi.mul hj
  unfold flux
  rw [step_add e₂ hh hk,step_mul e₂ hi hj,chain e₂ hp hf,chain e₂ hw hf,
    square e₂ hy,h.eqs.self_of_nhds.height]
  ring

lemma Local.balance_derivative (h : Local N F p) (hm : N.m =ᶠ[𝓝 (F p)] deriv N.p) :
    2 * (current N F p * (deriv N.p (F p) * step e₂ F p)) =
    step e₁ F p * (step e₂ F p * (deriv (deriv N.p) (F p) * step e₂ F p ^ 2 +
      2 * deriv N.p (F p) * N.l (F p) + deriv N.offset (F p))) +
    flux N F p * step e₁ (step e₂ F) p := by
  have he : (fun z => 2 * (N.p (F z) * current N F z)) =ᶠ[𝓝 p]
      (fun z => step e₁ F z * flux N F z) := by
    filter_upwards [h.near,h.analytic.continuousAt.eventually hm] with q hq hh
    exact hq.balance hh
  have hi : AnalyticAt ℝ (fun z => N.p (F z)) p := h.smooth.1.comp h.analytic
  have hj : AnalyticAt ℝ (fun z => N.p (F z) * current N F z) p := hi.mul h.current_analytic
  have hk : AnalyticAt ℝ (fun _ : Labels => (2 : ℝ)) p := analyticAt_const
  have hz : step e₂ (fun _ => (2 : ℝ)) p = 0 := by simp [step]
  have hh := step_eq e₂ he
  rw [step_mul e₂ hk hj,step_mul e₂ hi h.current_analytic,step_mul e₂
    (step_analytic h.analytic e₁) h.flux_analytic,mixed h.analytic,h.current_constant,
    hz,chain e₂ h.smooth.1 h.analytic,h.flux_derivative,mul_zero,mul_zero,zero_add,add_zero] at hh
  exact hh

end Oblique
end Circular
end Transnormal
end Heat.Flows
