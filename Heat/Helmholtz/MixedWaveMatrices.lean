module

public import Heat.Helmholtz.MixedWavePlane

@[expose] public section

/-! A third reading separates the surviving plane matrices when the directional quadratic is nonzero. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

lemma pair_zero {d b x y z : ℝ} (hn : d ≠ 0 ∨ b ≠ 0) (hz : 0 < z)
    (h₁ : d*x+b*y = 0) (h₂ : d*y-b*z*x = 0) : x = 0 ∧ y = 0 := by
  have hp : d^2 + b^2*z ≠ 0 := by
    rcases hn with hn|hn <;> exact ne_of_gt (by positivity)
  constructor
  · apply mul_left_cancel₀ hp
    linear_combination d*h₁ - b*h₂
  apply mul_left_cancel₀ hp
  linear_combination b*z*h₁ + d*h₂

lemma MatrixLaw.zero (h : MatrixLaw S R) (hp : Plane R t)
    (h₁ : R 1 1 = 0) (h₂ : R 1 2 = 0) (i j : Axis) : R i j = 0 := by
  have h₃ := h.reduce hp
  fin_cases i <;> fin_cases j <;>
    simp [hp.relate,h.symm 0 1,h.symm 0 2,h.symm 2 1,
      h₁,h₂,h₃,mul_zero]

lemma MatrixLaw.short (h : MatrixLaw S R) (hp : Plane R t) (hL : GoodLine S t)
    (h₀ : D S t * R 1 2 - J S t * R 1 1 = 0) :
    ∀ i j, R i j = 0 := by
  obtain ⟨h₁,h₂⟩ := pair_zero hL (show (0:ℝ) < 1 from one_pos) (h.line hp)
    (by rw [mul_one];exact h₀)
  exact h.zero hp h₁ h₂

end MixedWave

end Heat.Helmholtz.Rational
