module

public import Heat.Flows.PolarMetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Polar
open Heat.Weighted
open scoped ContDiff

variable {B : Set Point} {p c : Point} {θ : Scalar} {k ρ : ℝ}

/-- The second label in the sign-changing example. -/
def height (k : ℝ) : Scalar := fun p => cosh (k*p 2)/(k*r p)

def vertical (k : ℝ) (t : ℝ) := cosh (k*t)/k

lemma height_pos (hk : 0 < k) (hr : 0 < r p) : 0 < height k p :=
  div_pos (cosh_pos _) (mul_pos hk hr)

lemma height_analytic (hk : 0 < k) (hr : 0 < r p) : AnalyticAt ℝ (height k) p := by
  have hd := (radial_analytic hr).contDiffAt (n := ω)
  unfold height
  exact (show ContDiffAt ℝ ω _ p from
    (show ContDiffAt ℝ ω (fun z : Point => cosh (k*z 2)) p by simp only [cosh_eq]; fun_prop).div
      (contDiffAt_const.mul hd) (mul_pos hk hr).ne').analyticAt

lemma vertical_d (hk : 0 < k) : deriv (vertical k) = fun t => sinh (k*t) := by
  funext x
  unfold vertical
  rw [deriv_div_const,((hasDerivAt_id' x).const_mul k).cosh.deriv,mul_one]
  field_simp

lemma vertical_dd (hk : 0 < k) (t : ℝ) :
    deriv (deriv (vertical k)) t = k^2 * vertical k t := by
  rw [vertical_d hk,((hasDerivAt_id' t).const_mul k).sinh.deriv,mul_one]
  unfold vertical
  field_simp

lemma height_eq (hk : 0 < k) (hr : 0 < r p) : r p * height k p = vertical k (Z p) := by
  unfold height vertical Z
  field_simp

lemma height_local (hk : 0 < k) (hr : 0 < r p) :
    (fun z => r z * height k z) =ᶠ[𝓝 p] vertical k ∘ Z :=
  ((radial_analytic hr).continuousAt.eventually (lt_mem_nhds hr)).mono
    (fun _ h => height_eq hk h)

lemma height_grad (hk : 0 < k) (hr : 0 < r p) :
    height k p • gradient r p + r p • gradient (height k) p =
      sinh (k*p 2) • ![0,0,1] := by
  have h := grad_congr (height_local hk hr)
  rw [grad_mul (radial_analytic hr).differentiableAt (height_analytic hk hr).differentiableAt,
    grad_scalar (by unfold Z; fun_prop) (by unfold vertical; fun_prop),vertical_d hk,z_grad] at h
  exact h


lemma height_radial (hk : 0 < k) (hr : 0 < r p) :
    gradient r p ⬝ᵥ gradient (height k) p = -height k p / r p := by
  have h := congrArg (fun v => gradient r p ⬝ᵥ v) (height_grad hk hr)
  have hz : gradient r p ⬝ᵥ ![0,0,1] = 0 := by simp [grad_radius hr]
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,radius_unit hr,hz] at h
  exact (eq_div_iff hr.ne').mpr (by linarith)

lemma height_norm (hk : 0 < k) (hr : 0 < r p) :
    gradient (height k) p ⬝ᵥ gradient (height k) p =
      k^2 * (height k p)^2 + 1/(r p)^2 * ((height k p)^2 - 1) := by
  have he : r p • gradient (height k) p =
      sinh (k*p 2) • ![0,0,1] - height k p • gradient r p :=
    eq_sub_of_add_eq' (height_grad hk hr)
  have hz : gradient r p ⬝ᵥ ![0,0,1] = 0 := by simp [grad_radius hr]
  have hu : ![(0:ℝ),0,1] ⬝ᵥ ![0,0,1] = 1 := by simp
  have h := congrArg (fun v => v ⬝ᵥ v) he
  simp only [dotProduct_sub,sub_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    radius_unit hr,hz,dotProduct_comm ![0,0,1] (gradient r p),hu] at h
  have hv : cosh (k*p 2) = k*r p*height k p := by unfold height; field_simp
  have hc := cosh_sq_sub_sinh_sq (k*p 2)
  rw [hv] at hc
  field_simp
  linear_combination h - hc

lemma height_lap (hk : 0 < k) (hr : 0 < r p) :
    laplacian (height k) p = k^2 * height k p + 1/(r p)^2 * height k p := by
  have h := lap_congr (height_local hk hr)
  rw [lap_mul (radial_analytic hr).contDiffAt (height_analytic hk hr).contDiffAt,
    lap_scalar (by unfold Z; fun_prop) (by unfold vertical; fun_prop),vertical_dd hk,z_grad,lap_Z,
    height_radial hk hr,lap_radius hr,← height_eq hk hr] at h
  simp only [dot₃,Matrix.cons_val,mul_zero,mul_one,zero_add] at h
  field_simp at h ⊢
  linarith

end Polar
end Heat.Flows
