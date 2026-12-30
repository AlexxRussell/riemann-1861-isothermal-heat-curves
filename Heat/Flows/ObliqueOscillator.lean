module

public import Heat.Flows.ObliqueHeight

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

lemma Normal.linear_second (h : Normal α F p) :
    F p * step e₁ (step e₁ (reciprocal F)) p +
    2 * step e₁ F p * step e₁ (reciprocal F) p +
    reciprocal F p * step e₁ (step e₁ F) p = 0 := by
  have hw := h.inverse_analytic
  have hf := h.analytic
  have ha : AnalyticAt ℝ (fun q => F q * step e₁ (reciprocal F) q) p :=
    hf.mul (step_analytic hw e₁)
  have hb : AnalyticAt ℝ (fun q => reciprocal F q * step e₁ F q) p :=
    hw.mul (step_analytic hf e₁)
  have he : (fun q => F q * step e₁ (reciprocal F) q + reciprocal F q * step e₁ F q)
      =ᶠ[𝓝 p] fun _ => 0 := h.near.mono fun _ hv => hv.linear
  have hh := step_eq e₁ he
  rw [step_add e₁ ha hb,step_mul e₁ hf (step_analytic hw e₁),
    step_mul e₁ hw (step_analytic hf e₁),step_constant] at hh
  linear_combination hh

lemma Normal.oscillator (h : Normal α F p) :
    step e₁ (step e₁ (reciprocal F)) p + reciprocal F p = 0 := by
  obtain ⟨hs,ha,_⟩ := h.eqs.self_of_nhds
  simp only [canonical] at hs ha
  apply mul_left_cancel₀ (pow_ne_zero 2 h.label)
  linear_combination F p * h.linear_second - 2*step e₁ F p * h.linear +
    2 * reciprocal F p * hs - F p * reciprocal F p * ha

lemma Normal.harmonic (h : Normal α F p) :
    ∃ a d : ℝ, ∀ᶠ q in 𝓝 p, reciprocal F q = a * cos (q 0) + d * sin (q 0) := by
  have hw := h.inverse_analytic
  have hh := (step_analytic (step_analytic hw e₁) e₁).add hw
  obtain ⟨a,d,he⟩ := Bivariate.sinusoidal (Bivariate.atPoint hw)
    ((Bivariate.zero_iff hh).mpr (h.near.mono fun _ hv => hv.oscillator))
    ((Bivariate.zero_iff (step_analytic hw e₂)).mpr (h.near.mono fun _ hv => hv.inverse_height))
  have ha : AnalyticAt ℝ (fun q : Labels => a * cos (q 0) + d * sin (q 0)) p :=
    ContDiffAt.analyticAt (by fun_prop)
  exact ⟨a,d,(Bivariate.eq_iff hw ha).mp he⟩

end Oblique
end Circular
end Transnormal
end Heat.Flows
