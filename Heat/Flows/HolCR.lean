module

public import Heat.Flows.HolComplex

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {t : ℝ} {x y : Point} {D : Form} {z : Labels} {U : Set Labels} {F : Profile}

variable {f g : Labels → ℝ} {w : ℂ} {j : ℂ → ℂ} {G : ℝ → ℂ → ℂ}


def CR (f g : Labels → ℝ) (z : Labels) : Prop :=
  step e₁ g z = -step e₂ f z ∧ step e₂ g z = step e₁ f z

theorem cr (h : DifferentiableAt ℂ j (coords z)) :
    CR (realPart j) (imagPart j) z := by
  rw [CR,imag_step h,imag_step h,real_step h,real_step h]
  simp

lemma join_differential (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ (join f g) (coords z) ∧
    ∀ v, fderiv ℝ (join f g) (coords z) (coords v) =
      (step v f z : ℂ) + step v g z * Complex.I := by
  have hh : HasFDerivAt (fun y => (f y : ℂ) + g y * Complex.I)
      (Complex.ofRealCLM.comp (fderiv ℝ f z) +
        Complex.I • Complex.ofRealCLM.comp (fderiv ℝ g z)) z :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z hg.hasFDerivAt).mul_const Complex.I)
  have hp := hh
  rw [← coords.symm_apply_apply z] at hp
  have hd := hp.comp (coords z) coords.symm.hasFDerivAt
  rw [coords.symm_apply_apply] at hd
  refine ⟨hd.differentiableAt,fun v => ?_⟩
  have he := DFunLike.congr_fun hd.fderiv (coords v)
  change fderiv ℝ (join f g) (coords z) (coords v) =
    (step (coords.symm (coords v)) f z : ℂ) + Complex.I * step (coords.symm (coords v)) g z at he
  rw [coords.symm_apply_apply,mul_comm] at he
  exact he

theorem holomorphic (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (h : CR f g z) :
    HasDerivAt (join f g) ((step e₁ f z : ℂ) - Complex.I * step e₂ f z) (coords z) := by
  obtain ⟨hd,he⟩ := join_differential hf hg
  have hx := he e₁
  have hy := he e₂
  rw [x_one] at hx
  rw [y_imag] at hy
  have hc : fderiv ℝ (join f g) (coords z) Complex.I =
      Complex.I • fderiv ℝ (join f g) (coords z) 1 := by
    rw [hx,hy,h.1,h.2]
    apply Complex.ext <;> simp
  apply ((differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hd,hc⟩).hasDerivAt).congr_deriv
  rw [complexOfReal_deriv hd hc,hx,h.1]
  push_cast
  ring

end Hol
end Heat.Flows
