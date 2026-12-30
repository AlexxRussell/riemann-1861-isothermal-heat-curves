module

public import Heat.Flows.TranslationDiskFourth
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

open Spatial
variable {a b : Scalar} {k d : ℝ}

namespace FourthLifts
variable (H : FourthLifts p ρ k j h)
include H

lemma ratio :
    ∃ C : ℂ, C.re = 0 ∧ C.im ≠ 0 ∧ ∀ z ∈ disk p ρ, deriv h z = C*deriv j z := by
  obtain ⟨C,hC,he⟩ := H.toPair.ratio (k := 0) (d := 0)
    (by intro z hz; simp [H.orthogonal z hz])
  simp only [Complex.ofReal_zero,zero_mul,zero_add] at he
  refine ⟨C,hC,?_,he⟩
  intro hn
  have h₀ : C = 0 := Complex.ext hC hn
  obtain ⟨z,hz,ht⟩ := H.nonzero
  exact ht (by rw [he _ hz,h₀,zero_mul])

lemma factor (hk : k ≠ 0) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ z ∈ disk p ρ, deriv j z = A*Complex.exp (-h z) := by
  have hn : AnalyticOnNhd ℂ (fun z => -h z) (disk p ρ) :=
    fun z hz => (H.right z hz).neg
  obtain ⟨A,hA,he⟩ := phase (d := |k|) H.radius H.left hn
    (by intro z hz; rw [Complex.neg_re,H.speed z hz])
  exact ⟨A,norm_pos_iff.mp (hA.symm ▸ abs_pos.mpr hk),he⟩

lemma arguments {C : ℂ} (hC : C.re = 0) (he : ∀ z ∈ disk p ρ, deriv h z = C*deriv j z) :
    ∃ c : ℝ, ∀ z ∈ disk p ρ, (h z).im = C.im*(j z).re+c := by
  have ht (z) (hz : z ∈ disk p ρ) :
      HasDerivAt (fun w => h w - C*j w) 0 z := by
    refine ((H.right _ hz).differentiableAt.hasDerivAt.sub
      ((H.left _ hz).differentiableAt.hasDerivAt.const_mul C)).congr_deriv ?_
    rw [he _ hz,sub_self]
  obtain ⟨D,hD⟩ := uniform ht
  refine ⟨D.im,fun z hz => ?_⟩
  rw [← hD _ hz,Complex.sub_im,Complex.mul_im,hC]
  ring

end FourthLifts

end Disk
end TranslationODE
end Heat.Flows
