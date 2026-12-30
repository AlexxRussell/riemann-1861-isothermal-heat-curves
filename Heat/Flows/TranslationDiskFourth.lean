module

public import Heat.Flows.TranslationDiskMagnitude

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

structure FourthLifts (p : Point) (ρ k : ℝ) (j h : ℂ → ℂ) : Prop extends Pair p ρ j h where
  speed : ∀ z ∈ disk p ρ, ‖deriv j z‖ = |k| * exp (-(h z).re)
  orthogonal : ∀ z ∈ disk p ρ, (deriv h z / deriv j z).re = 0
  nonzero : ∃ z ∈ disk p ρ, deriv h z ≠ 0

lemma lift_fourth (H : Adapted (ball p ρ) a b) (hr : 0 < ρ) (hk : k ≠ 0)
    (ht : Fourth (ball p ρ) a b k) :
    ∃ j h, FourthLifts p ρ k j h ∧ EqOn (angleWeight k a) (realOf j) (ball p ρ) ∧
      EqOn (radiusLog k a b) (realOf h) (ball p ρ) := by
  obtain ⟨j,hj,he⟩ := (Chart.harmonic_angle H ht).complex hr
  obtain ⟨h,hh,hf⟩ := (Chart.harmonic_log H ht).complex hr
  have hs (x) (hx : x ∈ ball p ρ) :
      ‖deriv j (plane x)‖ = |k| * exp (-radiusLog k a b x) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← lift_norm hj he hx,Chart.magnitude H k hx]
  have hp : Pair p ρ j h := by
    refine ⟨hr,hj,hh,?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := onto hz
    exact norm_pos_iff.mp (by rw [hs _ hx]; positivity)
  refine ⟨j,h,⟨hp,?_,?_,?_⟩,he,hf⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := onto hz
    rw [hs _ hx,hf hx,real_eq]
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := onto hz
    have hm := lift_mixed hp he hf hx
    rw [Chart.orthogonal H ht hx] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hp.regular _ hz)))
  obtain ⟨x,hx,hn⟩ := Chart.variable_log H k hr
  exact ⟨plane x,projection hx,lift_nonzero hh hf hx hn⟩

end Disk
end TranslationODE
end Heat.Flows
