module

public import Heat.Helmholtz.Arc
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! Real and imaginary components of holomorphic profiles in a horizontal
plane, multiplied by a vertical exponential. -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


open Flows Matrix

def proj (x : Point) : ℂ := (x 0:ℂ) + x 1 * I

def point (z : ℂ) (t : ℝ) : Point := ![z.re,z.im,t]

@[simp] lemma proj_point (z : ℂ) (t : ℝ) : proj (point z t) = z := by
  simp [proj,point]

@[simp] lemma point_proj (x : Point) : point (proj x) (x 2) = x := by
  funext i
  fin_cases i <;> simp [point,proj]

lemma analytic_proj (x : Point) : AnalyticAt ℝ proj x := by
  have h (i : Fin 3) : AnalyticAt ℝ (fun x : Point => (x i:ℂ)) x :=
    (ofRealCLM.analyticAt _).comp ((ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).analyticAt _)
  exact (h 0).add ((h 1).mul analyticAt_const)

def mode (L : ℂ →L[ℝ] ℝ) (α : ℝ) (h : ℂ → ℂ) (x : Point) :=
  Real.exp (α*x 2) * L (h (proj x))

abbrev firstMode := mode reCLM
abbrev secondMode := mode imCLM

variable {x : Point} {h : ℂ → ℂ} {B : Set Point}

lemma near_analytic (ha : AnalyticAt ℂ h (proj x)) :
    ∀ᶠ y in 𝓝 x, AnalyticAt ℂ h (proj y) :=
  (analytic_proj x).continuousAt.eventually ha.eventually_analyticAt

lemma mode_analytic (L : ℂ →L[ℝ] ℝ) (α : ℝ) (ha : AnalyticAt ℂ h (proj x)) :
    AnalyticAt ℝ (mode L α h) x := by
  have hz : AnalyticAt ℝ (fun x : Point => x 2) x :=
    (ContinuousLinearMap.proj 2 : Point →L[ℝ] ℝ).analyticAt _
  have he : AnalyticAt ℝ (fun x : Point => Real.exp (α*x 2)) x :=
    (analyticAt_const.mul hz).rexp'
  exact he.mul ((L.analyticAt _).comp ((ha.restrictScalars (𝕜:=ℝ)).comp (analytic_proj x)))

lemma coord_zero (L : ℂ →L[ℝ] ℝ) (α : ℝ) (ha : AnalyticAt ℂ h (proj x)) :
    coordinate 0 (mode L α h) x = mode L α (deriv h) x := by
  have hu (t : ℝ) : mode L α h (Function.update x 0 t) =
      Real.exp (α*x 2) * L (h (t + (x 1:ℂ)*I)) := by
    simp [mode,proj,Function.update_of_ne]
  unfold coordinate
  simp only [hu]
  have hf : HasDerivAt (fun t : ℝ => (t:ℂ) + (x 1:ℂ)*I) 1 (x 0) := by
    simpa using! ((hasDerivAt_id' (x 0)).ofReal_comp.add_const ((x 1:ℂ)*I))
  have hd := ha.differentiableAt.hasDerivAt.comp (h:=fun t : ℝ => (t:ℂ) + (x 1:ℂ)*I) (x 0) hf
  simpa only [mul_one] using! ((L.hasFDerivAt.comp_hasDerivAt _ hd).const_mul
    (Real.exp (α*x 2))).deriv

lemma coord_one (L : ℂ →L[ℝ] ℝ) (α : ℝ) (ha : AnalyticAt ℂ h (proj x)) :
    coordinate 1 (mode L α h) x = mode L α (fun z => deriv h z * I) x := by
  have hu (t : ℝ) : mode L α h (Function.update x 1 t) =
      Real.exp (α*x 2) * L (h ((x 0:ℂ) + t*I)) := by
    simp [mode,proj,Function.update_of_ne]
  unfold coordinate
  simp only [hu]
  have hf : HasDerivAt (fun t : ℝ => (x 0:ℂ) + t*I) I (x 1) := by
    simpa using! (((hasDerivAt_id' (x 1)).ofReal_comp.mul_const I).const_add (x 0:ℂ))
  have hd := ha.differentiableAt.hasDerivAt.comp (h:=fun t : ℝ => (x 0:ℂ) + t*I) (x 1) hf
  exact ((L.hasFDerivAt.comp_hasDerivAt _ hd).const_mul (Real.exp (α*x 2))).deriv

lemma coord_two (L : ℂ →L[ℝ] ℝ) (α : ℝ) (h : ℂ → ℂ) (x : Point) :
    coordinate 2 (mode L α h) x = α * mode L α h x := by
  have hu (t : ℝ) : mode L α h (Function.update x 2 t) =
      Real.exp (α*t) * L (h (proj x)) := by
    simp [mode,proj,Function.update_of_ne]
  unfold coordinate
  simp only [hu]
  rw [(((hasDerivAt_id' (x 2)).const_mul α).exp.mul_const (L (h (proj x)))).deriv]
  unfold mode
  ring

end Heat.Helmholtz.Hol
