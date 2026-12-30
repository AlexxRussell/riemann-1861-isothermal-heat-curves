module

public import Heat.Flows.ObliqueInverse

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

def displacement (F : Labels → ℝ) (p : Labels) := F p * reciprocal F p - p 1

lemma Normal.linear (h : Normal α F p) :
    F p * step e₁ (reciprocal F) p + reciprocal F p * step e₁ F p = 0 := by
  apply mul_left_cancel₀ h.height
  linear_combination F p * h.inverse_step e₁ - reciprocal F p * h.mixed

lemma Normal.displaced (h : Normal α F p) :
    step e₁ (displacement F) p = 0 ∧ step e₂ (displacement F) p = 0 := by
  have ha : AnalyticAt ℝ (fun q => F q * reciprocal F q) p := h.analytic.mul h.inverse_analytic
  have hd (v) : step v (displacement F) p =
      F p * step v (reciprocal F) p + reciprocal F p * step v F p - v 1 := by
    unfold displacement
    rw [step_sub v ha (coord 1 p),step_mul v h.analytic h.inverse_analytic,step_pick]
  rw [hd,hd,h.linear,h.inverse_height,mul_zero,zero_add,mul_comm (reciprocal F p),h.inverse]
  simp [e₁,e₂]

lemma Normal.displacement_constant (h : Normal α F p) :
    ∃ t : ℝ, ∀ᶠ q in 𝓝 p, F q * reciprocal F q = q 1 + t := by
  have ha : AnalyticAt ℝ (displacement F) p :=
    (h.analytic.mul h.inverse_analytic).sub (coord 1 p)
  obtain ⟨t,ht⟩ := Bivariate.constant (Bivariate.atPoint ha)
    ((Bivariate.zero_iff (step_analytic ha e₁)).mpr (h.near.mono fun _ hv => hv.displaced.1))
    ((Bivariate.zero_iff (step_analytic ha e₂)).mpr (h.near.mono fun _ hv => hv.displaced.2))
  have he : displacement F =ᶠ[𝓝 p] fun _ => t :=
    (Bivariate.eq_iff ha (show AnalyticAt ℝ (fun _ : Labels => t) p from analyticAt_const)).mp ht
  exact ⟨t,he.mono fun _ hh => sub_eq_iff_eq_add'.mp hh⟩

end Oblique
end Circular
end Transnormal
end Heat.Flows
