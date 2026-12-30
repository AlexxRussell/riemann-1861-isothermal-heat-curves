module

public import Heat.Flows.Calculus

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE

/-- A four-sample test for an additive constant plus a single
exponential. It makes no reference to spatial coordinates. -/
def determinant (u : ℝ → ℝ) :=
  (u 1-u 0)*(u 3-u 2) - (u 2-u 1)^2

lemma values (k : ℝ) :
    exp (k*0) = 1 ∧ exp (k*1) = exp k ∧ exp (k*2) = exp k^2 ∧ exp (k*3) = exp k^3 := by
  simp only [mul_zero,mul_one,Real.exp_zero]
  have h₂ : exp (k*2) = exp k^2 := by rw [mul_two,Real.exp_add,pow_two]
  have h₃ : exp (k*3) = exp k^3 := by
    rw [show k*3 = k*2+k by ring,Real.exp_add,h₂]
    ring
  exact ⟨trivial,trivial,h₂,h₃⟩

lemma pure (c d k : ℝ) : determinant (fun t => c+d*exp (k*t)) = 0 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := values k
  simp only [determinant,h₀,h₁,h₂,h₃]
  ring

lemma jordan (c d k : ℝ) (hd : d ≠ 0) (hk : k ≠ 0) :
    determinant (fun t => (c+d*t)*exp (k*t)) < 0 := by
  have hn : exp k - 1 ≠ 0 := sub_ne_zero.mpr (fun he =>
    hk (Real.exp_injective (he.trans Real.exp_zero.symm)))
  have ht : determinant (fun t => (c+d*t)*exp (k*t)) =
      -(d^2 * exp k^2 * (exp k - 1)^2) := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := values k
    simp only [determinant,h₀,h₁,h₂,h₃]
    ring
  rw [ht]
  exact neg_lt_zero.mpr (mul_pos (mul_pos (sq_pos_of_ne_zero hd)
    (sq_pos_of_ne_zero (exp_pos _).ne')) (sq_pos_of_ne_zero hn))

end TranslationODE
end Heat.Flows
