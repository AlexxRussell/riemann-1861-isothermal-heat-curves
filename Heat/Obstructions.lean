module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Algebraic obstructions in the geometric and polynomial arguments

The hypotheses expose the precise coefficient equations used. The geometric
derivation of the equations and the reduction to a cubic are separate.
-/

namespace Heat

/-- The coefficient of an imaginary Laurent term is written as i times r. -/
theorem pole_excluded {m z l r : ℝ} (hm : 0 < m)
    (sq : z^2 - 2*l*z + 3*r^2 = 0)
    (lin : (3*m+4)*z = 2*l) (dif : (m+2)*r*z = 0) : l = 0 ∧ r = 0 := by
  by_cases h : z = 0
  · rw [h] at lin sq
    constructor
    · linarith
    · nlinarith
  · have hr : r = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp dif).resolve_right h)).resolve_left
      (by linarith)
    have hz : z - 2*l = 0 := by
      exact (mul_eq_zero.mp (show (z - 2*l)*z = 0 by rw [hr] at sq; linarith)).resolve_right h
    have hb : (3*m+3)*z = 0 := by linarith
    exact False.elim ((mul_ne_zero (by linarith : 3*m+3 ≠ 0) h) hb)

/-- At the formal value of scale zero, the four simple-fibre equations have
no complex root when the normalized drift b is real and nonpositive. -/
theorem simple_excluded (b : ℝ) (hb : b ≤ 0) (d e u v : ℂ)
    (hd : d ≠ 0) (he : e ≠ 0)
    (hu : 2*u^2 = -d*(b-3)*(b-4)) (hv : 2*v^2 = -e*(b-3)*(b-4))
    (hr : 2*u^2 + u*v = (b-4)*d) (hs : 2*v^2 + u*v = (b-4)*e) :
    False := by
  have h₁ : u*v = (b-2)*(b-4)*d := by linear_combination hr - hu
  have h₂ : u*v = (b-2)*(b-4)*e := by linear_combination hs - hv
  have hz : (4*((b : ℂ)-2)^2-(b-3)^2)*(b-4)^2*d*e = 0 := by
    calc
      _ = 4*((b-2)*(b-4)*d)*((b-2)*(b-4)*e) -
          (-d*(b-3)*(b-4))*(-e*(b-3)*(b-4)) := by ring
      _ = 4*(u*v)*(u*v) - 2*u^2*(2*v^2) := by rw [← h₁, ← h₂, hu, hv]
      _ = 0 := by ring
  have h4 : (b : ℂ)-4 ≠ 0 := by
    exact_mod_cast (by linarith : b-4 ≠ 0)
  have hq : (4*((b : ℂ)-2)^2 - (b-3)^2) ≠ 0 := by
    exact_mod_cast (by nlinarith [sq_nonneg b] : 4*(b-2)^2 - (b-3)^2 ≠ 0)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hq (pow_ne_zero 2 h4)) hd) he) hz

/-- Axis evaluation of the planar polynomial 3 |grad K|^2 + 2 K Laplace K
for K = u x^3 + w x^2 y + r x y^2 + s y^3. -/
def cubicAxis (u w r : ℝ) : ℝ :=
  3 * ((3*u)^2 + w^2) + 2*u*(6*u + 2*r)

theorem cubic_excluded (u w r s : ℝ) (hx : cubicAxis u w r = 0)
    (hy : cubicAxis s r w = 0) : u = 0 ∧ w = 0 ∧ r = 0 ∧ s = 0 := by
  have sum : 113*(u^2+s^2)+(2*u+3*r)^2+(2*s+3*w)^2 = 0 := by
    unfold cubicAxis at hx hy
    linear_combination 3*hx + 3*hy
  have hu : u = 0 := by
    by_contra hn
    nlinarith only [sum, sq_nonneg s, sq_nonneg (2*u+3*r), sq_nonneg (2*s+3*w),
      sq_pos_of_ne_zero hn]
  have hs : s = 0 := by
    by_contra hn
    nlinarith only [sum, sq_pos_of_ne_zero hn, sq_nonneg u, sq_nonneg (2*u+3*r),
      sq_nonneg (2*s+3*w)]
  rw [hu, hs] at sum
  refine ⟨hu, ?_, ?_, hs⟩
  · by_contra hn
    nlinarith only [sum, sq_pos_of_ne_zero hn, sq_nonneg r]
  · by_contra hn
    nlinarith only [sum, sq_pos_of_ne_zero hn, sq_nonneg w]

end Heat
