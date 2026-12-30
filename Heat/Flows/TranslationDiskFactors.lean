module

public import Heat.Flows.TranslationDiskThird
public import Heat.Flows.TranslationDiskDifferential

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

namespace ThirdLifts
variable (H : ThirdLifts p ρ k d j h)
include H

lemma symbol_law (hk : k ≠ 0) :
    ∃ D : ℂ, D ≠ 0 ∧ ∀ z ∈ disk p ρ, (symbol D k (j z)).re = (h z).re + d/k := by
  obtain ⟨C,hC,he⟩ := H.toPair.ratio H.weight
  let F := fun z => h z + C/(k:ℂ)
  have ht (z) (hz : z ∈ disk p ρ) : HasDerivAt F ((k:ℂ)*F z*deriv j z) z := by
    refine ((H.right _ hz).differentiableAt.hasDerivAt.add_const _).congr_deriv ?_
    rw [he z hz]
    unfold F
    have hn := Complex.ofReal_ne_zero.mpr hk
    field_simp
  obtain ⟨D,hD⟩ := solve H.left ht
  refine ⟨D,?_,?_⟩
  · intro hd
    have hh := H.toPair.at_center
    apply H.nonzero
    have hv : deriv h (plane p) = (k:ℂ)*F (plane p)*deriv j (plane p) :=
      ((H.right _ hh).differentiableAt.hasDerivAt.add_const (C/(k:ℂ))).unique (ht _ hh)
    rw [hv,hD _ hh,hd,symbol,zero_mul,mul_zero,zero_mul]
  intro z hz
  rw [← hD z hz]
  unfold F
  rw [Complex.add_re,Complex.div_ofReal_re,hC]

lemma factors (hk : k ≠ 0) :
    ∃ A D : ℂ, A ≠ 0 ∧ D ≠ 0 ∧ ‖A‖ = exp (-(d/k)) ∧
      (∀ z ∈ disk p ρ, deriv j z = A*Complex.exp (symbol D k (j z))) ∧
      ∀ z ∈ disk p ρ, (symbol D k (j z)).re = (h z).re + d/k := by
  obtain ⟨D,hD,he⟩ := H.symbol_law hk
  have ha : AnalyticOnNhd ℂ (symbol D k ∘ j) (disk p ρ) := fun z hz =>
    (show Differentiable ℂ (symbol D k) from
      fun w => (symbol_deriv D k w).differentiableAt).analyticAt (j z) |>.comp (H.left _ hz)
  obtain ⟨A,hA,hF⟩ := phase (d := exp (-(d/k))) H.radius H.left ha (by
    intro z hz
    rw [Function.comp_apply,H.speed z hz,he z hz,← Real.exp_add]
    congr 1
    ring)
  have h₀ : A ≠ 0 := norm_pos_iff.mp (hA.symm ▸ exp_pos _)
  exact ⟨A,D,h₀,hD,hA,hF,he⟩

end ThirdLifts

end Disk
end TranslationODE
end Heat.Flows
