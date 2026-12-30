module

public import Heat.Flows.SpectralProject

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
variable {f g : P} {a b : ℝ} {m n j : ℕ}

variable {v u : Vec} {y z : RealRow} {R : Rows} {p : Labels} {U : Set Labels}
    {K : Pick} {r : Words → Vec} {L : Words → RealRow}


lemma two_products (x y z : RealRow) (hx : x 0 = 0 ∧ x 3 = 0)
    (h : ∀ i, (projected i x y z).det = 0) :
    x 1 * (y 0*z 3 - y 3*z 0) = 0 ∧ x 2 * (y 0*z 3 - y 3*z 0) = 0 := by
  have he (j i : Fin 4) (h₀ : i.succAbove 0 = 0) (h₁ : i.succAbove 1 = j)
      (h₂ : i.succAbove 2 = 3) : x j * (y 0*z 3 - y 3*z 0) = 0 := by
    have hh := minor_zero _ _ _ _ (h i)
    simp only [det_fin_three,submatrix_apply,h₀,h₁,h₂] at hh
    change x 0*y j*z 3 - x 0*y 3*z j - x j*y 0*z 3 + x j*y 3*z 0 +
      x 3*y 0*z j - x 3*y j*z 0 = 0 at hh
    rw [hx.1,hx.2] at hh
    linear_combination -hh
  exact ⟨he _ 2 rfl rfl rfl,he _ 1 rfl rfl rfl⟩

lemma proportion (x y z : RealRow) (hx : x 0 = 0 ∧ x 3 = 0)
    (hy : y 1 = 0 ∧ y 2 = 0) (hz : z 1 = 0 ∧ z 2 = 0)
    (h : ∀ i, (projected i x y z).det = 0)
    (hn : x ≠ 0) (hm : y ≠ 0) : ∃ c : ℝ, z = c • y := by
  obtain ⟨h₁,h₂⟩ := two_products _ _ _ hx h
  have he : y 0 * z 3 - y 3 * z 0 = 0 := by
    by_contra hw
    have hl := (mul_eq_zero.mp h₁).resolve_right hw
    have hr := (mul_eq_zero.mp h₂).resolve_right hw
    exact hn (by funext i;fin_cases i <;> simp [hl,hr,hx.1,hx.2])
  by_cases h₀ : y 0 = 0
  · have h₃ : y 3 ≠ 0 := fun h' => hm (by funext i;fin_cases i <;> simp [h₀,h',hy.1,hy.2])
    have ha : z 0 = 0 := by simpa [h₀,h₃] using he
    exact ⟨z 3/y 3,by funext i;fin_cases i <;>
      simp [ha,h₀,hy.1,hy.2,hz.1,hz.2,div_mul_cancel₀ _ h₃]⟩
  refine ⟨z 0/y 0,?_⟩
  funext i
  fin_cases i <;> simp [hy.1,hy.2,hz.1,hz.2,div_mul_cancel₀ _ h₀]
  field_simp
  linear_combination he

end Spectral
end Heat.Flows
