module

public import Heat.Flows.SurfaceAxis
public import Heat.Flows.TransInfinite

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Surface
variable {g w c d : ℝ → ℝ} {P Q R T : Labels → ℝ} {y : Point}
open Heat.Helmholtz.Fiber.Envelope

open Heat.Weighted
variable {q : Point}

def radius (q : Point) (x : Point) := sqrt ((x-q) ⬝ᵥ (x-q))

lemma radius_sq (q x : Point) : radius q x ^ 2 = (x-q) ⬝ᵥ (x-q) := by
  apply Real.sq_sqrt
  rw [dot₃]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

lemma radius_pos (hx : x ≠ q) : 0 < radius q x := by
  refine lt_of_le_of_ne (sqrt_nonneg _) ?_
  intro hz
  have he := radius_sq q x
  rw [← hz,zero_pow (by decide)] at he
  exact hx (sub_eq_zero.mp (dotProduct_self_eq_zero.mp he.symm))

lemma radius_analytic (hx : x ≠ q) : AnalyticAt ℝ (radius q) x := by
  have h : AnalyticAt ℝ (fun y : Point => y-q) x := analyticAt_id.sub analyticAt_const
  have hn := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hx)
  exact ((anaDot h h).contDiffAt.sqrt hn).analyticAt

lemma radius_partials (q : Point) : Partials (fun y => radius q y ^ 2)
    (fun y => 2*(y 0-q 0)) (fun y => 2*(y 1-q 1)) (fun y => 2*(y 2-q 2)) := by
  simp_rw [radius_sq]
  constructor <;> funext x <;> apply coordinate_of_deriv <;>
    simp [dot₃,Function.update] <;> compute_derivative

lemma radius_gradient (hx : x ≠ q) : radius q x • gradient (radius q) x = x-q := by
  have he := (radius_partials q).grad x
  rw [square_grad (radius_analytic hx)] at he
  have hh : (2:ℝ) • (radius q x • gradient (radius q) x) = (2:ℝ) • (x-q) := by
    rw [smul_smul,he]
    funext i
    fin_cases i <;> rfl
  funext i
  exact mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0) (congrFun hh i)

lemma radius_unit (hx : x ≠ q) : gradient (radius q) x ⬝ᵥ gradient (radius q) x = 1 := by
  have he := radius_sq q x
  rw [← radius_gradient hx,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq] at he
  exact mul_left_cancel₀ (pow_ne_zero 2 (radius_pos hx).ne') (he.symm.trans (mul_one _).symm)

lemma radius_lap (hx : x ≠ q) : laplacian (radius q) x = 2 / radius q x := by
  have he := (radius_partials q).trace (x := x) (r := 2) (s := 2) (t := 2)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
  rw [lap_square (radius_analytic hx).contDiffAt,radius_unit hx] at he
  exact (eq_div_iff (radius_pos hx).ne').mpr (by linarith)

end Surface
end Transnormal
end Heat.Flows
