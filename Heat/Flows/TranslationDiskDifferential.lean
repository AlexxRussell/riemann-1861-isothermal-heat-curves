module

public import Heat.Flows.TranslationDiskSlope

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

lemma solve {k : ℝ} (hj : AnalyticOnNhd ℂ j (disk p ρ))
    (he : ∀ z ∈ disk p ρ, HasDerivAt h ((k:ℂ)*h z*deriv j z) z) :
    ∃ D, ∀ z ∈ disk p ρ, h z = symbol D k (j z) := by
  let F := fun z => h z * Complex.exp (-((k:ℂ)*j z))
  have hd (z) (hz : z ∈ disk p ρ) : HasDerivAt F 0 z := by
    apply ((he z hz).mul ((((hj z hz).differentiableAt.hasDerivAt.const_mul
      (k:ℂ)).neg).cexp)).congr_deriv
    ring
  obtain ⟨D,hD⟩ := uniform hd
  refine ⟨D,fun z hz => ?_⟩
  rw [symbol,← hD z hz]
  unfold F
  rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

end Disk
end TranslationODE
end Heat.Flows
