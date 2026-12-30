module

public import Heat.Helmholtz.DrivenSpace

@[expose] public section

/-! The prescribed germs and all their derivatives realize the formal input slots. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Driven
open Null (germs)
open Line (evaluate)
open Ray (Univariate)
open Realize (Space Spec Horizontal Bounded)
variable {J I : Type} {P : J → Poly (J ⊕ I)} {l : Fin 3}
  {y : J → ℝ} {g : I → germs 0} {z : J → germs 0}


def input (l : Fin 3) (g : I → germs 0) (k : I) (n : ℕ) :=
  (Ray.ordinary 0 l).act^[n] (g k)

lemma input_succ (l : Fin 3) (g : I → germs 0) (k : I) (n : ℕ) :
    input l g k (n+1) = Line.grad (input l g k n) l :=
  Function.iterate_succ_apply' _ _ _

lemma input_univariate (hg : ∀ k, Univariate l (g k)) (k : I) (n : ℕ) :
    Univariate l (input l g k n) := by
  induction n with
  | zero => exact hg k
  | succ n ih => rw [input_succ];exact ih.next

lemma input_spec (P : J → Poly (J ⊕ I)) (y : J → ℝ) (hg : ∀ k, Univariate l (g k))
    (k : I) (n : ℕ) : Spec (stage P l y g) (signal J I k n) (input l g k n) := by
  intro w
  induction w generalizing n with
  | nil => exact (applyAt_X (init l y g) (.inr (k,n))).symm
  | cons i w ih =>
    rw [Space.word,Space.word,shift]
    by_cases hi : i = l
    · subst i
      rw [ite_eq_left rfl]
      have he := ih (n+1)
      rw [input_succ] at he
      exact he
    rw [ite_eq_right hi,show (Realize.ringAt 0).D i (input l g k n) = 0
      from input_univariate hg k n i hi,Space.word_zero,Space.word_zero,map_zero,map_zero]

lemma signal_bound (P : J → Poly (J ⊕ I)) (y : J → ℝ) (hg : ∀ k, Univariate l (g k))
    (k : I) : ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ n, Bounded (stage P l y g) n M B (signal J I k 0) := by
  obtain ⟨M,B,hM,hB,ht⟩ := Cauchy.line_estimate 0 (g k) l
  refine ⟨M,B,hM,hB,fun n w _ => ?_⟩
  rw [←input_spec P y hg k 0 w]
  by_cases he : ∀ i ∈ w, i = l
  · rw [List.eq_replicate_length.mpr he,List.length_replicate]
    exact ht _
  push Not at he
  obtain ⟨i,hi,h'⟩ := he
  rw [Realize.Space.word_perm _ (List.perm_cons_erase hi),Space.word,
    show (Realize.ringAt 0).D i (input l g k 0) = 0 from hg k i h',
    Space.word_zero,map_zero,norm_zero]
  exact Realize.bound_pos hM hB _

end Driven

end Heat.Helmholtz.Rational
