module

public import Heat.Flows.PolarAngle

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Polar
open Heat.Weighted
open scoped ContDiff

variable {B : Set Point} {p c : Point} {θ : Scalar} {k ρ : ℝ}

lemma radial_analytic (hp : 0 < r p) : AnalyticAt ℝ r p := by
  have hz : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by rw [← r_sq];exact (sq_pos_of_pos hp).ne'
  exact ((show ContDiffAt ℝ ω (fun x : Point => x 0 ^ 2 + x 1 ^ 2) p by fun_prop).sqrt
    hz).analyticAt

lemma grad_radius (hp : 0 < r p) : gradient r p = ![p 0 / r p,p 1 / r p,0] := by
  have h₀ := congrFun square_partials.dx p
  have h₁ := congrFun square_partials.dy p
  have h₂ := congrFun square_partials.dz p
  simp only [coord_square (radial_analytic hp).contDiffAt] at h₀ h₁ h₂
  funext i
  fin_cases i
  · change coordinate 0 r p = p 0 / r p
    exact (eq_div_iff hp.ne').mpr (by linarith)
  · change coordinate 1 r p = p 1 / r p
    exact (eq_div_iff hp.ne').mpr (by linarith)
  · exact (mul_eq_zero.mp h₂).resolve_left (mul_ne_zero two_ne_zero hp.ne')

lemma radius_unit (hp : 0 < r p) : gradient r p ⬝ᵥ gradient r p = 1 := by
  rw [grad_radius hp,dot₃]
  simp only [Matrix.cons_val]
  field_simp
  linarith [r_sq p]

lemma lap_radius (hp : 0 < r p) : laplacian r p = 1 / r p := by
  have h := square_partials.trace (x := p) (r := 2) (s := 2) (t := 0)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
  rw [lap_square (radial_analytic hp).contDiffAt,radius_unit hp] at h
  exact (eq_div_iff hp.ne').mpr (by linarith)

def second : Scalar := fun p => p 1

lemma second_grad (p : Point) : gradient second p = ![0,1,0] := by
  unfold second
  rw [apply_grad]
  funext i
  fin_cases i <;> simp

lemma lap_second (p : Point) : laplacian second p = 0 := by
  have h : Partials second (fun _ => 0) (fun _ => 1) (fun _ => 0) := by
    constructor <;> funext q <;> apply coordinate_of_deriv <;>
      simp [second,Function.update] <;> compute_derivative
  simp [h.lap,coordinate]

namespace Branch
variable (h : Branch B θ) (hp : p ∈ B)

include h hp

lemma grad :
    gradient θ p = ![-sin (θ p) / r p,cos (θ p) / r p,0] := by
  have hr := h.away _ hp
  have hd := (radial_analytic hr).differentiableAt
  have ht := (h.ana _ hp).differentiableAt
  have hx : (fun z => r z * (cos ∘ θ) z) =ᶠ[𝓝 p] X := (h.dom.eventually_mem hp).mono h.x
  have hy : (fun z => r z * (sin ∘ θ) z) =ᶠ[𝓝 p] second := (h.dom.eventually_mem hp).mono h.y
  have ha := grad_congr hx
  have hb := grad_congr hy
  rw [grad_mul hd (differentiableAt_cos.comp p ht),grad_scalar ht differentiableAt_cos,
    Real.deriv_cos,x_grad] at ha
  rw [grad_mul hd (differentiableAt_sin.comp p ht),grad_scalar ht differentiableAt_sin,
    Real.deriv_sin,second_grad] at hb
  have h₀ (i : Fin 3) : gradient θ p i * r p =
      -sin (θ p) * ![(1:ℝ),0,0] i + cos (θ p) * ![(0:ℝ),1,0] i := by
    have h₁ := congrFun ha i
    have h₂ := congrFun hb i
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h₁ h₂
    linear_combination -sin (θ p) * h₁ + cos (θ p) * h₂ -
      gradient θ p i * r p * cos_sq_add_sin_sq (θ p)
  funext i
  fin_cases i
  · exact (eq_div_iff hr.ne').mpr (by simpa using h₀ 0)
  · exact (eq_div_iff hr.ne').mpr (by simpa using h₀ 1)
  · exact (mul_eq_zero.mp (show gradient θ p 2 * r p = 0 by simpa using h₀ 2)).resolve_right hr.ne'


lemma norm : gradient θ p ⬝ᵥ gradient θ p = 1/(r p)^2 := by
  have hr := h.away _ hp
  rw [h.grad hp,dot₃]
  simp only [Matrix.cons_val]
  field_simp
  linarith [cos_sq_add_sin_sq (θ p)]

lemma perpendicular : gradient r p ⬝ᵥ gradient θ p = 0 := by
  have hr := h.away _ hp
  rw [grad_radius hr,h.grad hp,dot₃]
  simp only [Matrix.cons_val]
  field_simp
  linear_combination sin (θ p) * h.x p hp - cos (θ p) * h.y p hp

lemma harmonic : laplacian θ p = 0 := by
  have hr := h.away _ hp
  have hd := (radial_analytic hr).contDiffAt (n := 2)
  have ht := (h.ana _ hp).contDiffAt (n := 2)
  have hx : (fun z => r z * (cos ∘ θ) z) =ᶠ[𝓝 p] X := (h.dom.eventually_mem hp).mono h.x
  have hy : (fun z => r z * (sin ∘ θ) z) =ᶠ[𝓝 p] second := (h.dom.eventually_mem hp).mono h.y
  have ha := lap_congr hx
  have hb := lap_congr hy
  rw [lap_mul hd (g := cos ∘ θ) ht.cos,lap_scalar ht contDiff_cos.contDiffAt,
    grad_scalar (ht.differentiableAt (by decide)) differentiableAt_cos,Real.deriv_cos',deriv.fun_neg,
    Real.deriv_sin,dotProduct_smul,h.perpendicular hp,smul_eq_mul,mul_zero,lap_X] at ha
  rw [lap_mul hd (g := sin ∘ θ) ht.sin,lap_scalar ht contDiff_sin.contDiffAt,
    grad_scalar (ht.differentiableAt (by decide)) differentiableAt_sin,Real.deriv_sin,Real.deriv_cos,
    dotProduct_smul,h.perpendicular hp,smul_eq_mul,mul_zero,lap_second] at hb
  simp only [Function.comp_apply] at ha hb
  apply (mul_eq_zero.mp (show r p * laplacian θ p = 0 by
    linear_combination -sin (θ p) * ha + cos (θ p) * hb -
      r p * laplacian θ p * cos_sq_add_sin_sq (θ p))).resolve_left hr.ne'

end Branch
end Polar
end Heat.Flows
