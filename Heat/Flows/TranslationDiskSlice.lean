module

public import Heat.Flows.TranslationDiskProjection

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz Transnormal.Translation Transnormal.Translation.Conformal
open Quadratic Bivariate Heat.Weighted
open scoped ContDiff
namespace Disk

variable {p x : Point} {q : Labels} {ρ : ℝ} {z : ℂ} {f g : Scalar} {j h : ℂ → ℂ}

lemma section_eq (p x : Point) : sectionAt p (base x) = Function.update x 2 (p 2) := by
  funext i
  fin_cases i <;> rfl

lemma descends (ha : AnalyticOnNhd ℝ f (ball p ρ))
    (hz : ∀ y ∈ ball p ρ, gradient f y 2 = 0) :
    EqOn f ((f ∘ sectionAt p) ∘ base) (ball p ρ) := by
  intro x hx
  let γ := Function.update x (2 : Fin 3)
  let S := γ ⁻¹' ball p ρ
  have ho : IsOpen S := (open_ball p ρ).preimage
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_update x 2 t).continuousAt)
  have hc : Convex ℝ S := by
    intro a ha b hb c d h₁ h₂ h₃
    have h₄ : γ (c • a + d • b) = c • γ a + d • γ b := by
      funext i
      fin_cases i <;> simp [γ] <;> rw [← add_mul,h₃,one_mul]
    exact show γ _ ∈ ball p ρ from h₄.symm ▸
      (convex_physical_ball p ρ (show γ a ∈ _ from ha) hb h₁ h₂ h₃)
  have hd (t) (ht : t ∈ S) : HasDerivAt (f ∘ γ) 0 t := by
    have hh := (ha (γ t) ht).differentiableAt
    apply (hh.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x 2 t)).congr_deriv
    rw [derivative_dot hh,dotProduct_single,mul_one,hz _ ht]
  have hh : γ (x 2) = x := Function.update_eq_self _ _
  have he : γ (p 2) ∈ ball p ρ := by
    rw [show γ (p 2) = _ from (section_eq p x).symm]
    exact section_mem (q := base x) (projection hx)
  have hv := constant_on_interval ho hc.isPreconnected hd _ (show γ (x 2) ∈ ball p ρ from
    hh.symm ▸ hx) _ he
  simp only [Function.comp_apply,hh] at hv
  rw [Function.comp_apply,Function.comp_apply,section_eq]
  exact hv

end Disk
end TranslationODE
end Heat.Flows
