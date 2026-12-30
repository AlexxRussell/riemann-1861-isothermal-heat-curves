module

public import Heat.Helmholtz.InnerBall

@[expose] public section

/-! The complex roots on a real radial line are at the exact Euclidean
distance of the source, divided by the length of the real direction. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

open Reg

variable {p v : Point} {y : E} {z : ℂ}

def mixed (p v : Point) (y : E) :=
  (y 0-p 0)*v 0 + (y 1-p 1)*v 1 + (y 2-p 2)*v 2

def quadratic (p v : Point) (y : E) (z : ℂ) :=
  (radius (embed p) y : ℂ) - 2*z*(mixed p v y : ℂ) + z^2*(v ⬝ᵥ v : ℝ)

lemma quadratic_real (p v : Point) (y : E) (t : ℝ) :
    quadratic p v y t = (radius (embed (p+t • v)) y : ℂ) := by
  simp only [quadratic,radius,Fin.sum_univ_succ,mixed,dot₃]
  simp [embed]
  ring

lemma radial_distance (p v : Point) (t : ℝ) :
    radius (embed p) (embed (p+t • v)) = t^2 * (v ⬝ᵥ v) := by
  simp [radius,Fin.sum_univ_succ,embed,dot₃]
  ring

lemma quadratic_root (h : quadratic p v y z = 0) :
    radius (embed p) y = ‖z‖^2 * (v ⬝ᵥ v) := by
  by_cases hz : z.im = 0
  · have he : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hz]
    rw [← he,quadratic_real,Complex.ofReal_eq_zero] at h
    have hh : embed (p+z.re • v) = y := by
      by_contra hn
      exact (radius_pos hn).ne' h
    rw [← hh,radial_distance,← he,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp only [quadratic,pow_two,Complex.add_im,Complex.sub_im,Complex.mul_im,
    Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.zero_im,Complex.zero_re,Complex.re_ofNat,Complex.im_ofNat] at hi hr
  have he : mixed p v y = z.re * (v ⬝ᵥ v) := by
    apply mul_left_cancel₀ hz
    linear_combination -hi / 2
  rw [he] at hr
  rw [Complex.sq_norm,Complex.normSq_apply]
  linear_combination hr

lemma quadratic_ne (hr : v ⬝ᵥ v < radius (embed p) y) (hz : ‖z‖ ≤ 1) :
    quadratic p v y z ≠ 0 := by
  intro h
  have he := quadratic_root h
  have hn : 0 ≤ v ⬝ᵥ v := by
    simp only [dot₃]
    nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
  exact (not_lt_of_ge (he.trans_le (mul_le_of_le_one_left hn
    (pow_le_one₀ (norm_nonneg _) hz)))) hr

end Heat.Helmholtz.Taylor
