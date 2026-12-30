module

public import Heat.Weighted.Calculus
public import Heat.Flows.Frame

@[expose] public section

/-! Cylindrical coordinates on the half-space y > 0. The sign choice fixes
the square root of r+x. Differentiating the two square identities avoids
angular branch cuts. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


def upper : Set Point := {p | 0 < p 1}
def X : Scalar := fun p => p 0
def Z : Scalar := fun p => p 2
def r : Scalar := fun p => √(p 0 ^ 2 + p 1 ^ 2)
def T : Scalar := fun p => √(r p + p 0)
def H : Scalar := fun p => T p / r p
def s : Scalar := fun p => r p + p 2
def Q : Scalar := fun p => H p * s p

variable {p : Point}

lemma upper_open : IsOpen upper := isOpen_lt continuous_const (continuous_apply 1)

lemma r_sq (p : Point) : r p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  unfold r
  exact sq_sqrt (by positivity)

lemma r_pos (hp : p ∈ upper) : 0 < r p := by
  have : 0 < p 1 := hp
  unfold r
  positivity

lemma rx_pos (hp : p ∈ upper) : 0 < r p + p 0 := by
  have hy : 0 < p 1 := hp
  nlinarith [r_sq p,r_pos hp,sq_pos_of_pos hy]

lemma T_sq (hp : p ∈ upper) : T p ^ 2 = r p + p 0 := sq_sqrt (rx_pos hp).le

lemma T_pos (hp : p ∈ upper) : 0 < T p := sqrt_pos.mpr (rx_pos hp)

lemma H_pos (hp : p ∈ upper) : 0 < H p := div_pos (T_pos hp) (r_pos hp)

lemma Hr (hp : p ∈ upper) : H p * r p = T p :=
  div_mul_cancel₀ _ (r_pos hp).ne'

lemma smooth_r (hp : p ∈ upper) : ContDiffAt ℝ 2 r p := by
  have h : 0 < p 1 := hp
  exact (show ContDiffAt ℝ 2 (fun x : Point => x 0 ^ 2 + x 1 ^ 2) p by fun_prop).sqrt
    (by positivity)

lemma smooth_X (p : Point) : ContDiffAt ℝ 2 X p := by unfold X; fun_prop

lemma smooth_Z (p : Point) : ContDiffAt ℝ 2 Z p := by unfold Z; fun_prop

lemma smooth_T (hp : p ∈ upper) : ContDiffAt ℝ 2 T p :=
  ((smooth_r hp).add (smooth_X p)).sqrt (rx_pos hp).ne'

lemma smooth_H (hp : p ∈ upper) : ContDiffAt ℝ 2 H p :=
  (smooth_T hp).div (smooth_r hp) (r_pos hp).ne'

lemma smooth_s (hp : p ∈ upper) : ContDiffAt ℝ 2 s p :=
  (smooth_r hp).add (smooth_Z p)

lemma smooth_Q (hp : p ∈ upper) : ContDiffAt ℝ 2 Q p :=
  (smooth_H hp).mul (smooth_s hp)

lemma x_grad (p : Point) : gradient X p = ![1,0,0] := by
  unfold X
  rw [apply_grad]
  funext i
  fin_cases i <;> simp

lemma z_grad (p : Point) : gradient Z p = ![0,0,1] := by
  unfold Z
  rw [apply_grad]
  funext i
  fin_cases i <;> simp

lemma lap_X (p : Point) : laplacian X p = 0 := by
  have h : Partials X (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
    constructor <;> funext q <;> apply coordinate_of_deriv <;>
      simp [X,Function.update] <;> compute_derivative
  simp [h.lap,coordinate]

lemma lap_Z (p : Point) : laplacian Z p = 0 := by
  have h : Partials Z (fun _ => 0) (fun _ => 0) (fun _ => 1) := by
    constructor <;> funext q <;> apply coordinate_of_deriv <;>
      simp [Z,Function.update] <;> compute_derivative
  simp [h.lap,coordinate]

lemma square_partials : Partials (fun x => r x ^ 2) (fun x => 2*x 0)
    (fun x => 2*x 1) (fun _ => 0) := by
  simp only [r_sq]
  constructor <;> funext q <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma grad_r (hp : p ∈ upper) : gradient r p = ![p 0 / r p,p 1 / r p,0] := by
  have h₀ := congrFun square_partials.dx p
  have h₁ := congrFun square_partials.dy p
  have h₂ := congrFun square_partials.dz p
  simp only [coord_square (smooth_r hp)] at h₀ h₁ h₂
  have hr := (r_pos hp).ne'
  funext i
  fin_cases i
  · change coordinate 0 r p = p 0 / r p
    exact (eq_div_iff hr).mpr (by linarith)
  · change coordinate 1 r p = p 1 / r p
    exact (eq_div_iff hr).mpr (by linarith)
  · exact (mul_eq_zero.mp h₂).resolve_left (mul_ne_zero two_ne_zero hr)

lemma norm_r (hp : p ∈ upper) : gradient r p ⬝ᵥ gradient r p = 1 := by
  rw [grad_r hp,dot₃]
  simp only [Matrix.cons_val]
  have hr := (r_pos hp).ne'
  field_simp
  linarith [r_sq p]

lemma lap_r (hp : p ∈ upper) : laplacian r p = 1 / r p := by
  have h := square_partials.trace (x := p) (r := 2) (s := 2) (t := 0)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
  rw [lap_square (smooth_r hp),norm_r hp] at h
  exact (eq_div_iff (r_pos hp).ne').mpr (by linarith)

lemma grad_s (hp : p ∈ upper) : gradient s p = gradient r p + gradient Z p :=
  grad_add ((smooth_r hp).differentiableAt (by decide)) ((smooth_Z p).differentiableAt (by decide))

lemma norm_s (hp : p ∈ upper) : gradient s p ⬝ᵥ gradient s p = 2 := by
  have hn := norm_r hp
  rw [grad_s hp,z_grad,grad_r hp,dot₃]
  rw [grad_r hp,dot₃] at hn
  simp only [Pi.add_apply,Matrix.cons_val] at *
  linarith

lemma lap_s (hp : p ∈ upper) : laplacian s p = 1 / r p := by
  rw [show s = (fun p => r p + Z p) from rfl,lap_add (smooth_r hp) (smooth_Z p),
    lap_r hp,lap_Z,add_zero]

end Heat.Weighted
