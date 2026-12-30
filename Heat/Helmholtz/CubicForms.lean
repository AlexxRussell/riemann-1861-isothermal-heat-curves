module

public import Heat.Helmholtz.SheetGram

@[expose] public section

/-! Explicit formulas for the irreducible cubic. The first pair stays
regular even when the imaginary component of the profile vanishes. -/

noncomputable section
namespace Heat.Helmholtz.Hol.Cube
open Complex Set Filter Flows Matrix
open scoped ComplexConjugate
open scoped Topology ContDiff


def secondProfile (c : ℝ) (h : ℂ → ℂ) (z : ℂ) := h z ^ 2 + c

def inputA (h : ℂ → ℂ) := firstMode 1 h

def inputB (c : ℝ) (h : ℂ → ℂ) := firstMode 2 (secondProfile c h)

def relation (a b : ℝ) := 2*a*b - (4/3)*a^3

def outC (c : ℝ) (h : ℂ → ℂ) (x : Point) := relation (inputA h x) (inputB c h x)

lemma first_value (h : ℂ → ℂ) (x : Point) : inputA h x = Real.exp (x 2)*(h (proj x)).re := by
  simp [inputA,firstMode,mode]

lemma second_value (c : ℝ) (h : ℂ → ℂ) (x : Point) :
    inputB c h x = Real.exp (x 2)^2*((h (proj x)).re^2-(h (proj x)).im^2+c) := by
  simp [inputB,secondProfile,firstMode,mode,sq,two_mul,Real.exp_add]

lemma third_formula (c : ℝ) (h : ℂ → ℂ) :
    outC c h = firstMode 3 (fun z => (2/3:ℂ)*h z ^ 3 + 2*c*h z) := by
  funext x
  rw [outC,relation,first_value,second_value]
  simp only [firstMode,mode,reCLM_apply,
    show 3 * x 2 = x 2 + x 2 + x 2 by ring,Real.exp_add]
  simp [pow_succ,mul_re,mul_im]
  ring

def gradA (E u r s : ℝ) : Point := ![E*r,-E*s,E*u]
def gradB (c E u v r s : ℝ) : Point :=
  ![2*E^2*(u*r-v*s),-2*E^2*(u*s+v*r),2*E^2*(u^2-v^2+c)]

variable {x : Point} {h : ℂ → ℂ} {z : ℂ}

lemma second_analytic (c : ℝ) (ha : AnalyticAt ℂ h z) :
    AnalyticAt ℂ (secondProfile c h) z :=
  (ha.pow 2).add analyticAt_const

lemma second_deriv (c : ℝ) (ha : AnalyticAt ℂ h z) :
    deriv (secondProfile c h) z = 2*h z*deriv h z := by
  unfold secondProfile
  simpa using! ((ha.differentiableAt.hasDerivAt.fun_pow 2).add_const (c:ℂ)).deriv

lemma ga (ha : AnalyticAt ℂ h (proj x)) :
    gradient (inputA h) x = gradA (Real.exp (x 2)) (h (proj x)).re
      (deriv h (proj x)).re (deriv h (proj x)).im := by
  rw [inputA,firstMode,mode_grad _ _ ha]
  simp [gradA,mode]

lemma gb (c : ℝ) (ha : AnalyticAt ℂ h (proj x)) :
    gradient (inputB c h) x = gradB c (Real.exp (x 2)) (h (proj x)).re (h (proj x)).im
      (deriv h (proj x)).re (deriv h (proj x)).im := by
  rw [inputB,firstMode,mode_grad _ _ (second_analytic c ha)]
  funext i
  fin_cases i <;> simp [gradB,mode,second_deriv c ha,sq,two_mul,Real.exp_add,
    show (secondProfile c h (proj x)).re =
      (h (proj x)).re*(h (proj x)).re-(h (proj x)).im*(h (proj x)).im+c by
        simp [secondProfile,sq]] <;> ring

end Heat.Helmholtz.Hol.Cube
