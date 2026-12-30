module

public import Heat.Helmholtz.BiWaveFifth

@[expose] public section

/-! Two coordinate readings suffice for vectors perpendicular to a fixed normal. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace BiWave
open Null (germs)
open Parametric (Ends slopes SpaceAt eye Injects Budget Available)
open Module (finrank)
variable {N Y Z : Point} {i j k l m : Axis}

variable {T : Fifth}

def Separates (N : Point) (i j : Axis) :=
  ∀ U : Point, N ⬝ᵥ U = 0 → U i = 0 → U j = 0 → U = 0

lemma axes (hn : N ≠ 0) :
    ∃ i j, Separates N i j ∧ N ⨯₃ axis i ≠ 0 := by
  by_cases h : N 0 ≠ 0
  · refine ⟨1,2,?_,?_⟩
    · intro U hu h₁ h₂
      rw [dotProduct,Fin.sum_univ_three,h₁,h₂,mul_zero,mul_zero,add_zero,add_zero] at hu
      have h₀ := (mul_eq_zero.mp hu).resolve_left h
      exact funext fun i => by fin_cases i <;> assumption
    exact fun he => h (by simpa [axis,cross_apply] using congrFun he 2)
  by_cases h' : N 1 ≠ 0
  · refine ⟨0,2,?_,?_⟩
    · intro U hu h₀ h₂
      rw [dotProduct,Fin.sum_univ_three,h₀,h₂,mul_zero,mul_zero,zero_add,add_zero] at hu
      have h₁ := (mul_eq_zero.mp hu).resolve_left h'
      exact funext fun i => by fin_cases i <;> assumption
    exact fun he => h' (by simpa [axis,cross_apply] using congrFun he 2)
  replace h := not_not.mp h
  replace h' := not_not.mp h'
  have ht : N 2 ≠ 0 := fun hh => hn (funext fun i => by fin_cases i <;> assumption)
  refine ⟨0,1,?_,?_⟩
  · intro U hu h₀ h₁
    rw [dotProduct,Fin.sum_univ_three,h₀,h₁,mul_zero,mul_zero,zero_add,zero_add] at hu
    have h₂ := (mul_eq_zero.mp hu).resolve_left ht
    exact funext fun i => by fin_cases i <;> assumption
  exact fun he => ht (by simpa [axis,cross_apply] using congrFun he 1)

def ray (r : ℤ) : Point := ![1,(r:ℝ),0]

lemma direction (hn : N ≠ 0) : ∃ j : Fin 11, N ⨯₃ ray j.val ≠ 0 := by
  by_contra! h
  have h₁ : N 1 = 0 := by simpa [ray,cross_apply] using congrFun (h 0) 2
  have h₂ : N 2 = 0 := by simpa [ray,cross_apply] using congrFun (h 0) 1
  have h₀ : N 0 = 0 := by simpa [ray,cross_apply,h₁] using congrFun (h 1) 2
  exact hn (funext fun i => by fin_cases i <;> assumption)

end BiWave

end Heat.Helmholtz.Rational
