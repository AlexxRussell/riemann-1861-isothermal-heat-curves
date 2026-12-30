module

public import Heat.Flows.TranslationDiskHorizontal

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

open Spatial
variable {a b : Scalar} {k d : ℝ}

lemma lift_norm (ha : AnalyticOnNhd ℂ j (disk p ρ)) (he : EqOn f (realOf j) (ball p ρ))
    (hx : x ∈ ball p ρ) : gradient f x ⬝ᵥ gradient f x = ‖deriv j (plane x)‖^2 := by
  rw [grad_congr (he.eventuallyEq_of_mem ((open_ball _ _).mem_nhds hx)),
    real_norm (ha _ (projection hx))]

lemma lift_nonzero (ha : AnalyticOnNhd ℂ j (disk p ρ)) (he : EqOn f (realOf j) (ball p ρ))
    (hx : x ∈ ball p ρ) (hn : gradient f x ≠ 0) : deriv j (plane x) ≠ 0 := by
  intro hh
  apply hn
  apply dotProduct_self_eq_zero.mp
  rw [lift_norm ha he hx,hh,norm_zero]
  norm_num

lemma lift_mixed (H : Pair p ρ j h) (hj : EqOn f (realOf j) (ball p ρ))
    (hh : EqOn g (realOf h) (ball p ρ)) (hx : x ∈ ball p ρ) :
    gradient f x ⬝ᵥ gradient g x =
      (deriv h (plane x)/deriv j (plane x)).re * ‖deriv j (plane x)‖^2 := by
  rw [grad_congr (hj.eventuallyEq_of_mem ((open_ball _ _).mem_nhds hx)),
    grad_congr (hh.eventuallyEq_of_mem ((open_ball _ _).mem_nhds hx)),H.mixed hx]

structure ThirdLifts (p : Point) (ρ k d : ℝ) (j h : ℂ → ℂ) : Prop extends Pair p ρ j h where
  speed : ∀ z ∈ disk p ρ, ‖deriv j z‖ = exp (h z).re
  weight : ∀ z ∈ disk p ρ, (deriv h z / deriv j z).re = k*(h z).re + d
  nonzero : deriv h (plane p) ≠ 0

end Disk
end TranslationODE
end Heat.Flows
