module

public import Heat.Flows.SpectralBudget

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
variable {f g : P} {a b : ℝ} {m n j : ℕ}


/-- The degree is bounded above. The prescribed coefficient is allowed
to vanish, so the bound need not be attained. -/
structure Top (f : P) (n : ℕ) (a : ℝ) : Prop where
  le : f.natDegree ≤ n
  eq : f.coeff n = a

namespace Top

lemma zero (n : ℕ) : Top 0 n 0 := ⟨by simp,by simp⟩
lemma one : Top 1 0 1 := ⟨by simp,by simp⟩
lemma monomial (n : ℕ) : Top (X^n) n 1 := ⟨by simp,coeff_X_pow_self _⟩

lemma add (h : Top f n a) (k : Top g n b) : Top (f+g) n (a+b) :=
  ⟨natDegree_add_le_of_degree_le h.le k.le,by rw [coeff_add,h.eq,k.eq]⟩

lemma neg (h : Top f n a) : Top (-f) n (-a) :=
  ⟨by rw [natDegree_neg];exact h.le,by rw [coeff_neg,h.eq]⟩

lemma sign (h : Top f n a) (s : ℤˣ) : Top (s • f) n (s • a) := by
  rcases Int.units_eq_one_or s with rfl|rfl
  · simpa using h
  simpa using h.neg

lemma mul (h : Top f n a) (k : Top g m b) : Top (f*g) (n+m) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.le k.le),
    by rw [coeff_mul_add_eq_of_natDegree_le h.le k.le,h.eq,k.eq]⟩

lemma raise (h : Top f n a) (hm : n < m) : Top f m 0 :=
  ⟨h.le.trans hm.le,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.le hm)⟩

lemma trim (h : Top (f * X^j) (n+j) a) : Top f n a := by
  have he := h.eq
  rw [coeff_mul_X_pow] at he
  refine ⟨?_,he⟩
  by_cases hf : f = 0
  · simp [hf]
  have hd := h.le
  rw [natDegree_mul_X_pow j hf] at hd
  omega

lemma sum {ι : Type*} (s : Finset ι) {f : ι → P} {a : ι → ℝ}
    (h : ∀ i, Top (f i) n (a i)) : Top (∑ i ∈ s, f i) n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero n
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi];exact (h i).add ih

lemma prod {ι : Type*} (s : Finset ι) {f : ι → P} {a : ι → ℝ} {m : ι → ℕ}
    (h : ∀ i, Top (f i) (m i) (a i)) :
    Top (∏ i ∈ s, f i) (∑ i ∈ s, m i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

end Top

end Spectral
end Heat.Flows
