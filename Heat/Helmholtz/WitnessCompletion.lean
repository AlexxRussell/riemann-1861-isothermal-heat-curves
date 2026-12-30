module

public import Heat.Helmholtz.WitnessCylinderClass
public import Heat.Helmholtz.NullCubicGraph
public import Heat.Helmholtz.CubicIdentity

@[expose] public section

/-! The profiles a b plus an arbitrary analytic function of a have Hessian determinant minus one. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

open Bivariate (step step_second)

def bilinear (f : ℝ → ℝ) (q : Labels) := f (q 0) + q 0 * q 1

lemma bilinear_analytic {f : ℝ → ℝ} (h : ∀ z, AnalyticAt ℝ f z) (q : Labels) :
    AnalyticAt ℝ (bilinear f) q :=
  ((h (q 0)).comp (f := fun z : Labels => z 0) (Null.label_coord_ana q 0)).add
    ((Null.label_coord_ana q 0).mul (Null.label_coord_ana q 1))

lemma bilinear_step {f : ℝ → ℝ} (h : ∀ z, AnalyticAt ℝ f z) :
    step e₂ (bilinear f) = fun q => q 0 := by
  funext q
  apply (Null.step_line (bilinear_analytic h q) e₂).unique
  simp only [bilinear,e₂,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val,mul_zero,
    add_zero,mul_one]
  compute_derivative

lemma bilinear_det {f : ℝ → ℝ} (h : ∀ z, AnalyticAt ℝ f z) (q : Labels) :
    Null.detH (bilinear f) q = -1 := by
  have hs (v : Labels) : step v (fun z => z 0) q = v 0 := by
    rw [step,(hasFDerivAt_apply (𝕜:=ℝ) 0 q).fderiv]
    rfl
  rw [Null.detH,←step_second e₁ e₂ (bilinear_analytic h q),←step_second e₂ e₂
    (bilinear_analytic h q),bilinear_step h,hs,hs]
  simp [e₁,e₂]

theorem bilinear_branch {f : ℝ → ℝ} (h : ∀ z, AnalyticAt ℝ f z)
    (he : ∀ x, c x = f (a x) + a x * b x) (hu : U.Nonempty) :
    Branch.HasInverse U a b c := by
  obtain ⟨x,hx⟩ := hu
  exact ⟨x,hx,bilinear f,bilinear_analytic h _,Eventually.of_forall he,
    by rw [bilinear_det h];norm_num⟩

end Heat.Helmholtz.Witness
