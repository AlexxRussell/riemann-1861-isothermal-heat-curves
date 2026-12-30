module

public import Heat.Flows.TranslationDiskProjection
public import Mathlib.Analysis.Complex.AbsMax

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

lemma uniform (hj : ∀ w ∈ disk p ρ, HasDerivAt j 0 w) :
    ∃ c, ∀ z ∈ disk p ρ, j z = c :=
  Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun _ hz => (hj _ hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (hj _ hz).deriv)

lemma modulus {d : ℝ} (hr : 0 < ρ) (hj : DifferentiableOn ℂ j (disk p ρ))
    (he : ∀ w ∈ disk p ρ, ‖j w‖ = d) :
    ∀ z ∈ disk p ρ, j z = j (plane p) := by
  have hm : plane p ∈ disk p ρ := Metric.mem_ball_self hr
  have ht : IsMaxOn (norm ∘ j) (disk p ρ) (plane p) :=
    fun _ hz => (he _ hz).le.trans (he _ hm).ge
  exact fun z hz => Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball _ _).isPreconnected Metric.isOpen_ball hj hm ht hz

lemma real_constant {d : ℝ} (hr : 0 < ρ) (hj : ∀ w ∈ disk p ρ, DifferentiableAt ℂ j w)
    (he : ∀ w ∈ disk p ρ, (j w).re = d) :
    ∃ c, ∀ z ∈ disk p ρ, j z = c := by
  have ht := modulus (j := Complex.exp ∘ j) (d := exp d) hr
    (fun z hz => ((hj z hz).cexp).differentiableWithinAt)
    (fun z hz => by rw [Function.comp_apply,Complex.norm_exp,he z hz])
  apply uniform
  intro z hz
  have hh : Complex.exp ∘ j =ᶠ[𝓝 z] fun _ => Complex.exp (j (plane p)) :=
    (Metric.isOpen_ball.eventually_mem hz).mono ht
  have hp := ((hj z hz).hasDerivAt.cexp).unique
    ((hasDerivAt_const z (Complex.exp (j (plane p)))).congr_of_eventuallyEq hh)
  have hz' : deriv j z = 0 := (mul_eq_zero.mp hp).resolve_left (Complex.exp_ne_zero _)
  exact hz' ▸ (hj z hz).hasDerivAt

end Disk
end TranslationODE
end Heat.Flows
