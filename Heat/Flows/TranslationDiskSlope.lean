module

public import Heat.Flows.TranslationDiskPair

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

/-- Recover the missing phase from the modulus using the maximum
modulus principle. -/
lemma phase {d : ℝ} (hr : 0 < ρ) (hj : AnalyticOnNhd ℂ j (disk p ρ))
    (hh : AnalyticOnNhd ℂ h (disk p ρ))
    (hs : ∀ z ∈ disk p ρ, ‖deriv j z‖ = d * exp (h z).re) :
    ∃ A : ℂ, ‖A‖ = d ∧ ∀ z ∈ disk p ρ, deriv j z = A*Complex.exp (h z) := by
  let G (z : ℂ) := deriv j z * Complex.exp (-h z)
  have ha : DifferentiableOn ℂ G (disk p ρ) := fun _ hz =>
    ((hj _ hz).deriv.differentiableAt.mul
      (hh _ hz).differentiableAt.neg.cexp).differentiableWithinAt
  have hm (z) (hz : z ∈ disk p ρ) : ‖G z‖ = d := by
    unfold G
    rw [norm_mul,Complex.norm_exp,Complex.neg_re,hs z hz,
      mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  refine ⟨G (plane p),hm _ (Metric.mem_ball_self hr),fun z hz => ?_⟩
  rw [← modulus hr ha hm _ hz]
  unfold G
  rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

end Disk
end TranslationODE
end Heat.Flows
