module

public import Heat.Flows.ObliqueReduction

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

def reciprocal (F : Labels → ℝ) (p : Labels) := (step e₂ F p)⁻¹

structure Normal (α : ℝ) (F : Labels → ℝ) (p : Labels) : Prop extends
    Local (canonical α 1 0) F p where
  scale : α ≠ 0
  label : F p ≠ 0
  height : step e₂ F p ≠ 0

lemma Normal.near (h : Normal α F p) : ∀ᶠ q in 𝓝 p, Normal α F q := by
  filter_upwards [h.toLocal.near,h.analytic.continuousAt.eventually_ne h.label,
    (step_analytic h.analytic e₂).continuousAt.eventually_ne h.height] with q hi hj hk
  exact ⟨hi,h.scale,hj,hk⟩

lemma Normal.inverse (h : Normal α F p) :
    step e₂ F p * reciprocal F p = 1 := mul_inv_cancel₀ h.height

lemma Normal.inverse_analytic (h : Normal α F p) : AnalyticAt ℝ (reciprocal F) p :=
  (step_analytic h.analytic e₂).inv h.height

lemma Normal.inverse_step (h : Normal α F p) (v : Labels) :
    step e₂ F p * step v (reciprocal F) p + reciprocal F p * step v (step e₂ F) p = 0 := by
  have he : (fun q => step e₂ F q * reciprocal F q) =ᶠ[𝓝 p] fun _ => 1 :=
    h.near.mono fun _ hu => hu.inverse
  rw [← step_mul v (step_analytic h.analytic e₂) h.inverse_analytic,step_eq v he,step_constant]

lemma Normal.inverse_height (h : Normal α F p) : step e₂ (reciprocal F) p = 0 := by
  have he := h.inverse_step e₂
  rw [h.eqs.self_of_nhds.height] at he
  simpa [canonical,h.height] using he

lemma Normal.mixed (h : Normal α F p) :
    F p * step e₁ (step e₂ F) p = step e₂ F p * step e₁ F p := by
  have hf : HasDerivAt (canonical α 1 0).p (α*(2*F p)) (F p) := by
    simpa [canonical] using ((hasDerivAt_id' (F p)).pow 2).const_mul α
  have ht : HasDerivAt (canonical α 1 0).t (-2*F p) (F p) := by
    simpa [canonical,Pi.neg_def,Pi.pow_def] using ((hasDerivAt_id' (F p)).pow 2).neg
  have he := h.first e₁
  rw [h.eqs.self_of_nhds.angle,hf.deriv,ht.deriv] at he
  simp only [canonical] at he
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h.scale h.label) h.height)
  linear_combination -he/2

end Oblique
end Circular
end Transnormal
end Heat.Flows
