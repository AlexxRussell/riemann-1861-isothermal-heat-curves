module

public import Heat.Helmholtz.RealizeProduct

@[expose] public section

/-! A fixed polynomial changes the majorant constant, uniformly in the order and the exponential factor. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

variable {A I : Type*} [CommRing A] {s : I → A} {a b : A}

variable {E : Space A}

lemma Bounded.constant (E : Space A) (j : ℤ) (hB : 0 ≤ B) :
    Bounded E n (2*‖(j:ℝ)‖) B (j:A) := by
  intro w _
  cases w with
  | nil =>
    simp only [Space.word,List.length_nil,map_intCast,bound,pow_zero,weight,Nat.factorial_zero,
      Nat.cast_one,tailWeight,Nat.cast_zero]
    exact le_of_eq (by ring)
  | cons i w =>
    rw [Space.word,E.constant,E.word_zero,map_zero,norm_zero]
    exact bound_pos (by positivity) hB _

def Generates (s : I → A) := Function.Surjective (applyAt s)

lemma polynomial (s : I → A) (E : Space A) (hM : 0 ≤ M) (q : Poly I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (B : ℝ), 0 ≤ B →
      (∀ i, Bounded E N M B (s i)) → Bounded E N C B (applyAt s q) := by
  induction q using MvPolynomial.induction_on with
  | C j =>
    rw [applyAt_C]
    exact ⟨2*‖(j:ℝ)‖,by positivity,fun _ _ hB _ => Bounded.constant E j hB⟩
  | add f g hf hg =>
    obtain ⟨C,hC,hf⟩ := hf
    obtain ⟨D,hD,hg⟩ := hg
    rw [map_add]
    exact ⟨C+D,add_nonneg hC hD,fun N B hB h => Bounded.add (hf N B hB h) (hg N B hB h)⟩
  | mul_X f i hf =>
    obtain ⟨C,hC,hf⟩ := hf
    rw [map_mul,applyAt_X]
    exact ⟨4*C*M,by positivity,fun N B hB h =>
      Bounded.product (hf N B hB h) (h i) hC hM hB⟩

lemma Generates.bound (hg : Generates s) (E : Space A) (hM : 0 ≤ M) (a : A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (B : ℝ), 0 ≤ B →
      (∀ i, Bounded E N M B (s i)) → Bounded E N C B a := by
  obtain ⟨q,rfl⟩ := hg a
  exact polynomial s E hM q

end Realize

end Heat.Helmholtz.Rational
