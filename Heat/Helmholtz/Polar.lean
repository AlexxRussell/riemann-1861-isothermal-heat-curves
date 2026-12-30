module

public import Heat.Helmholtz.Circle

@[expose] public section

/-! Radial, Euler and angular derivatives on the disk. No division by the
radius occurs in the identity for the Helmholtz operator. -/

noncomputable section
namespace Heat.Helmholtz.Cyl
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {x u v w : Point} {r θ : ℝ} {f : Scalar}

def value (x u v : Point) (f : Scalar) (r θ : ℝ) := f (rim x u v r θ)

def speed (x u v : Point) (f : Scalar) (r θ : ℝ) :=
  gradient f (rim x u v r θ) ⬝ᵥ ray u v θ

def euler (x u v : Point) (f : Scalar) (r θ : ℝ) := r * speed x u v f r θ

def accel (x u v : Point) (f : Scalar) (r θ : ℝ) :=
  speed x u v f r θ + r * (D (ray u v θ) (gradient f) (rim x u v r θ) ⬝ᵥ ray u v θ)

def spin (x u v : Point) (f : Scalar) (r θ : ℝ) :=
  gradient f (rim x u v r θ) ⬝ᵥ (r • az u v θ)

def bend (x u v : Point) (f : Scalar) (r θ : ℝ) :=
  (D (r • az u v θ) (gradient f) (rim x u v r θ) ⬝ᵥ (r • az u v θ)) - euler x u v f r θ

lemma d_dot {a b : ℝ → Point} {c d : Point}
    (ha : HasDerivAt a c θ) (hb : HasDerivAt b d θ) :
    HasDerivAt (fun t => a t ⬝ᵥ b t) (c ⬝ᵥ b θ + a θ ⬝ᵥ d) θ := by
  rw [hasDerivAt_pi] at ha hb
  simp only [dot₃]
  exact ((((ha 0).fun_mul (hb 0)).fun_add ((ha 1).fun_mul (hb 1))).fun_add
    ((ha 2).fun_mul (hb 2))).congr_deriv (by ring)

lemma d_speed (hf : AnalyticAt ℝ f (rim x u v r θ)) :
    HasDerivAt (fun s => value x u v f s θ) (speed x u v f r θ) r := by
  apply (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt r (d_radius x u v r θ)).congr_deriv
  exact D_grad _ hf

lemma d_accel (hf : AnalyticAt ℝ f (rim x u v r θ)) :
    HasDerivAt (fun s => euler x u v f s θ) (accel x u v f r θ) r := by
  have he := (anaGrad hf).differentiableAt.hasFDerivAt.comp_hasDerivAt r (d_radius x u v r θ)
  apply ((hasDerivAt_id' r).fun_mul (d_dot he (hasDerivAt_const r (ray u v θ)))).congr_deriv
  rw [dotProduct_zero,add_zero,one_mul]
  rfl

lemma d_spin (hf : AnalyticAt ℝ f (rim x u v r θ)) :
    HasDerivAt (value x u v f r) (spin x u v f r θ) θ := by
  apply (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt θ (d_angle x u v r θ)).congr_deriv
  exact D_grad _ hf

lemma d_bend (hf : AnalyticAt ℝ f (rim x u v r θ)) :
    HasDerivAt (spin x u v f r) (bend x u v f r θ) θ := by
  have he := (anaGrad hf).differentiableAt.hasFDerivAt.comp_hasDerivAt θ (d_angle x u v r θ)
  apply (d_dot he ((d_az u v θ).const_smul r)).congr_deriv
  rw [smul_neg,dotProduct_neg,dotProduct_smul,smul_eq_mul,← sub_eq_add_neg]
  rfl

lemma polar_trace (F : Frame3 u v w) (hf : AnalyticAt ℝ f (rim x u v r θ)) :
    r * accel x u v f r θ + bend x u v f r θ =
      r^2 * (laplacian f (rim x u v r θ) -
        D w (gradient f) (rim x u v r θ) ⬝ᵥ w) := by
  have he := (ray_frame F θ).trace (fderiv ℝ (gradient f) (rim x u v r θ)).toLinearMap
  change divergence (gradient f) (rim x u v r θ) =
    D (ray u v θ) _ _ ⬝ᵥ _ + D (az u v θ) _ _ ⬝ᵥ _ + D w _ _ ⬝ᵥ _ at he
  rw [← divergence_grad hf,he,accel,bend,euler,D_vec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul]
  ring

end Heat.Helmholtz.Cyl
