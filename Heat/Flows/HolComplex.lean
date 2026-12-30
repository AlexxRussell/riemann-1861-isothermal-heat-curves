module

public import Heat.Flows.HolProject
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Conformal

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


def coords : Labels ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z 0 : ℂ) + z 1 * Complex.I
      invFun := fun z => ![z.re,z.im]
      left_inv := by
        intro z
        funext i
        fin_cases i <;> simp
      right_inv := by intro z; simp
      map_add' := by intro x y; simp;ring
      map_smul' := by intro c x; simp [Complex.real_smul];ring }

@[simp] lemma coord_re (z : Labels) : (coords z).re = z 0 := by
  change ((z 0 : ℂ) + z 1 * Complex.I).re = _
  simp

@[simp] lemma coord_im (z : Labels) : (coords z).im = z 1 := by
  change ((z 0 : ℂ) + z 1 * Complex.I).im = _
  simp

@[simp] lemma x_one : coords e₁ = 1 := by
  apply Complex.ext <;> simp [e₁]

@[simp] lemma y_imag : coords e₂ = Complex.I := by
  apply Complex.ext <;> simp [e₂]

def realPart (j : ℂ → ℂ) (z : Labels) := (j (coords z)).re
def imagPart (j : ℂ → ℂ) (z : Labels) := (j (coords z)).im
def join (f g : Labels → ℝ) (w : ℂ) :=
  (f (coords.symm w) : ℂ) + (g (coords.symm w) : ℂ)*Complex.I

@[simp] lemma real_join (f g : Labels → ℝ) : realPart (join f g) = f := by
  ext z
  simp [realPart,join]

@[simp] lemma imag_join (f g : Labels → ℝ) : imagPart (join f g) = g := by
  ext z
  simp [imagPart,join]

lemma real_analytic (h : AnalyticAt ℂ j (coords z)) : AnalyticAt ℝ (realPart j) z :=
  (Complex.reCLM.analyticAt _).comp ((show AnalyticAt ℝ j (coords z) from h.restrictScalars).comp (coords.analyticAt _))

lemma imag_analytic (h : AnalyticAt ℂ j (coords z)) : AnalyticAt ℝ (imagPart j) z :=
  (Complex.imCLM.analyticAt _).comp ((show AnalyticAt ℝ j (coords z) from h.restrictScalars).comp (coords.analyticAt _))

lemma real_step (h : DifferentiableAt ℂ j (coords z)) (v : Labels) :
    step v (realPart j) z = (deriv j (coords z)*coords v).re := by
  have hd := h.hasDerivAt.complexToReal_fderiv.comp z (coords.hasFDerivAt)
  exact DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp z hd).fderiv v

lemma imag_step (h : DifferentiableAt ℂ j (coords z)) (v : Labels) :
    step v (imagPart j) z = (deriv j (coords z)*coords v).im := by
  have hd := h.hasDerivAt.complexToReal_fderiv.comp z (coords.hasFDerivAt)
  exact DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp z hd).fderiv v

end Hol
end Heat.Flows
