module

public import Heat.Helmholtz.CubicForms

@[expose] public section

/-! The planar Jacobian and vertical derivative together enforce
submersivity. Along each fibre the two diagonal Gram entries are an
invertible affine change of the two rescaled conformal factors. -/

noncomputable section
namespace Heat.Helmholtz.Hol.Cube
open Complex Set Filter Flows Matrix
open scoped ComplexConjugate
open scoped Topology ContDiff


lemma vector_ne {c E u v r s : ℝ} (hc : c ≠ 0) (hE : E ≠ 0) (hn : r*r+s*s ≠ 0) :
    gradA E u r s ⨯₃ gradB c E u v r s ≠ 0 := by
  intro he
  have hr := congrFun he 0
  have hs := congrFun he 1
  have hv := congrFun he 2
  simp [crossProduct,gradA,gradB] at hr hs hv
  have hv' : -2 * E^3 * (r*r+s*s) * v = 0 := by linear_combination hv
  have h₁ : -2 * E^3 * (r*r+s*s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hE)) hn
  have hv0 := (mul_eq_zero.mp hv').resolve_left h₁
  subst v
  have h₂ : -2 * E^3 * c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hE)) hc
  have hr' : -2 * E^3 * c * r = 0 := by linear_combination hs
  have hs' : -2 * E^3 * c * s = 0 := by linear_combination hr
  apply hn
  rw [(mul_eq_zero.mp hr').resolve_left h₂,(mul_eq_zero.mp hs').resolve_left h₂]
  norm_num

variable {x : Point} {h : ℂ → ℂ} {c : ℝ}

lemma submersion (hc : c ≠ 0) (ha : AnalyticAt ℂ h (proj x)) (hn : deriv h (proj x) ≠ 0) :
    regular (inputA h) (inputB c h) x := by
  rw [regular,ga ha,gb c ha]
  apply vector_ne hc (Real.exp_ne_zero _)
  rw [← normSq_apply]
  simpa

lemma first_gram (c : ℝ) (ha : AnalyticAt ℂ h (proj x)) :
    gram (inputA h) (inputB c h) x 0 =
      (inputA h x)^2 + Real.exp (x 2)^2 * normSq (deriv h (proj x)) := by
  simp only [gram,ga ha,first_value]
  simp [gradA,normSq_apply]
  ring

lemma last_gram (c : ℝ) (ha : AnalyticAt ℂ h (proj x)) :
    gram (inputA h) (inputB c h) x 2 -
      4*(2*(inputA h x)^2-inputB c h x)*gram (inputA h) (inputB c h) x 0 =
    4*(inputB c h x)^2 - 4*(2*(inputA h x)^2-inputB c h x)*(inputA h x)^2 +
      4*c*Real.exp (2*x 2)^2 * normSq (deriv h (proj x)) := by
  rw [first_gram c ha,first_value,second_value]
  simp only [gram,gb c ha]
  simp [gradB,normSq_apply,two_mul,Real.exp_add]
  ring

end Heat.Helmholtz.Hol.Cube
