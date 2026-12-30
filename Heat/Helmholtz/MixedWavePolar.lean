module

public import Heat.Helmholtz.MixedWaveControl

@[expose] public section

/-! The two exceptional quadratic equations have at most two common finite directions unless the matrix is scalar. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

def ScalarMatrix (S : Axis → Point) :=
  ∃ c : ℝ, ∀ i j, S i j = if i=j then c else 0

lemma scalar_of_three (h : ∀ i j, S i j = S j i)
    {a b c : ℝ} (ha : a ≠ b) (hb : a ≠ c) (hc : b ≠ c)
    (h₁ : ¬ GoodLine S a) (h₂ : ¬ GoodLine S b) (h₃ : ¬ GoodLine S c) : ScalarMatrix S := by
  simp only [GoodLine,not_or,not_not,D,J] at h₁ h₂ h₃
  have ab := sub_ne_zero.mpr ha
  have ac := sub_ne_zero.mpr hb
  have bc := sub_ne_zero.mpr hc
  have h₄ : S 0 0 = S 2 2 := by
    apply mul_left_cancel₀ (mul_ne_zero ab (mul_ne_zero ac bc))
    linear_combination (b-c)*h₁.1 - (a-c)*h₂.1 + (a-b)*h₃.1
  have h₅ : S 0 1 = 0 := by
    apply mul_left_cancel₀ ab
    rw [h₄,h 1 0] at h₁ h₂
    linear_combination (h₂.1 - h₁.1)/2
  have h₆ : S 1 1 = S 2 2 := by
    rw [h₄,h 1 0,h₅] at h₁
    linear_combination h₁.1
  have h₇ : S 0 2 = 0 := by
    apply mul_left_cancel₀ ab
    rw [h 2 0] at h₁ h₂
    linear_combination (h₂.2 - h₁.2)/2
  have h₈ : S 1 2 = 0 := by
    rw [h 2 0,h 2 1,h₇] at h₁
    linear_combination h₁.2/2
  exact ⟨S 2 2,fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [h₄,h₅,h₆,h₇,h₈,h 1 0,h 2 0,h 2 1]⟩

end MixedWave

end Heat.Helmholtz.Rational
