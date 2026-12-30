module

public import Heat.Helmholtz.ConicPoint

@[expose] public section

/-! The chart and the point at infinity cover the projective isotropic cone. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


def Isotropic (w : Direction) := w ≠ 0 ∧ w ⬝ᵥ w = 0

lemma direction_isotropic (s : Option ℂ) : Isotropic (direction s) := by
  cases s with
  | none =>
    rw [direction_none]
    constructor
    · intro he
      have := congrFun he 0
      norm_num at this
    · simp [dotProduct,Fin.sum_univ_three]
      linear_combination (1/4 : ℂ) * Complex.I_sq
  | some z =>
    rw [direction_some]
    constructor
    · intro he
      have hz := congrFun he 2
      simp only [Matrix.cons_val,Pi.zero_apply] at hz
      have := congrFun he 0
      norm_num [hz] at this
    · simp [dotProduct,Fin.sum_univ_three]
      linear_combination ((1+z^2)^2/4) * Complex.I_sq

variable {w : Direction}

lemma Isotropic.chart (h : Isotropic w) : ∃ (s : Option ℂ) (c : ℂ), c ≠ 0 ∧ w = c • direction s := by
  let c := w 0 - Complex.I * w 1
  have hc : c*(w 0 + Complex.I*w 1) = -w 2^2 := by
    have he := h.2
    simp only [dotProduct,Fin.sum_univ_three] at he
    unfold c
    linear_combination he - (w 1)^2 * Complex.I_sq
  by_cases h0 : c = 0
  · have h2 : w 2 = 0 := by
      rw [h0,zero_mul] at hc
      by_contra hne
      exact pow_ne_zero 2 hne (by simpa using hc.symm : w 2 ^ 2 = 0)
    have he : w 0 = Complex.I * w 1 := sub_eq_zero.mp h0
    have h1 : w 1 ≠ 0 := by
      intro hz
      apply h.1
      funext i
      fin_cases i <;> simp [he,hz,h2]
    refine ⟨none,-2*w 0,by rw [he]; exact mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero h1),?_⟩
    rw [direction_none]
    funext i
    fin_cases i <;> simp [he,h2]
    all_goals first | linear_combination w 1 * Complex.I_sq | ring
  refine ⟨some (w 2/c), c, h0, ?_⟩
  rw [direction_some]
  funext i
  fin_cases i <;> simp
  · field_simp
    linear_combination hc
  · field_simp
    linear_combination -Complex.I * hc + 2 * c * w 1 * Complex.I_sq
  · field_simp

end Heat.Helmholtz.Conic
