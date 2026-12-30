module

public import Heat.Helmholtz.NullStrip
public import Heat.Helmholtz.Product
public import Mathlib.Analysis.Complex.Conformal

@[expose] public section

/-! The real Cauchy-Riemann equations on horizontal slices give a complex derivative. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol

variable {x : Point} {f g : Scalar} {B : Set Point} {d : ℝ} {F : Point → ℂ}

def combine (f g : Scalar) (d : ℝ) (x : Point) :=
  (f x : ℂ) + I*((g x/d:ℝ):ℂ)

@[simp] lemma combine_re (f g : Scalar) (d : ℝ) (x : Point) :
    (combine f g d x).re = f x := by simp [combine]

@[simp] lemma combine_im (f g : Scalar) (d : ℝ) (x : Point) :
    (combine f g d x).im = g x/d := by simp [combine]

lemma analytic_combine (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (hd : d ≠ 0) :
    AnalyticAt ℝ (combine f g d) x := by
  have h : AnalyticAt ℝ (fun x => g x/d) x := hg.div analyticAt_const hd
  exact ((ofRealCLM.analyticAt _).comp hf).add
    (analyticAt_const.mul ((ofRealCLM.analyticAt _).comp h))

lemma D_combine (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (hd : d ≠ 0) (u : Point) :
    (D u (combine f g d) x).re = D u f x ∧ (D u (combine f g d) x).im = D u g x/d := by
  have h := analytic_combine hf hg hd
  constructor
  · simpa only [reCLM_apply,combine_re] using (D_component h u reCLM).symm
  have he := (D_component h u imCLM).symm
  simp only [imCLM_apply,combine_im] at he
  rw [he,D_div _ hg (show AnalyticAt ℝ (fun _ => d) x from analyticAt_const) hd,D_const]
  field_simp
  ring

lemma Horizontal.cr (h : Horizontal B f g d) (hx : x ∈ B)
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    D (axis 1) (combine f g d) x = I • D (axis 0) (combine f g d) x := by
  obtain ⟨hx₁,hx₂⟩ := D_combine hf hg h.nonzero (axis 0)
  obtain ⟨hy₁,hy₂⟩ := D_combine hf hg h.nonzero (axis 1)
  have h₁ := h.first _ hx
  have h₂ := h.second _ hx
  unfold dx dy at h₁ h₂
  have hd := h.nonzero
  apply Complex.ext <;> simp [smul_eq_mul,hx₁,hx₂,hy₁,hy₂] <;> field_simp <;> first
    | linear_combination h₁
    | linear_combination h₂

def horizontalLift : ℂ →L[ℝ] Point :=
  ContinuousLinearMap.pi ![reCLM,imCLM,0]

lemma horizontal_one : horizontalLift 1 = axis 0 := by
  ext i
  fin_cases i <;> simp [horizontalLift,axis]

lemma horizontal_I : horizontalLift I = axis 1 := by
  ext i
  fin_cases i <;> simp [horizontalLift,axis]

lemma has_horizontal (z : ℂ) (t : ℝ) :
    HasFDerivAt (fun w => point w t) horizontalLift z := by
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · exact reCLM.hasFDerivAt
  · exact imCLM.hasFDerivAt
  exact hasFDerivAt_const _ _

lemma holomorphic_slice (hf : AnalyticAt ℝ F x)
    (h : D (axis 1) F x = I • D (axis 0) F x) :
    DifferentiableAt ℂ (fun z => F (point z (x 2))) (Hol.proj x) := by
  have hn : DifferentiableAt ℝ F (point (Hol.proj x) (x 2)) := by simpa using hf.differentiableAt
  have he := hn.hasFDerivAt.comp (Hol.proj x) (has_horizontal (Hol.proj x) (x 2))
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨he.differentiableAt,?_⟩
  change fderiv ℝ (F ∘ fun z => point z (x 2)) (Hol.proj x) I =
    I • fderiv ℝ (F ∘ fun z => point z (x 2)) (Hol.proj x) 1
  rw [he.fderiv]
  simp only [ContinuousLinearMap.comp_apply,horizontal_I,horizontal_one,point_proj]
  exact h

end Heat.Helmholtz.Null
