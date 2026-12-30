module

public import Heat.Helmholtz.DrivenBounds

@[expose] public section

/-! Local analytic existence for polynomial ordinary differential systems with prescribed forcing. -/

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


lemma polynomial {E : Space (Poly (Slots J I))}
    (h : ∀ a, Spec E (base J I a) (Sum.elim z g a)) (q : Poly (J ⊕ I)) :
    Spec E (applyAt (base J I) q) (applyAt (Sum.elim z g) q) := by
  induction q using MvPolynomial.induction_on with
  | C j => rw [applyAt_C,applyAt_C];exact Spec.int E 0 j
  | add A B ha hb =>
    rw [map_add,map_add]
    exact ha.add hb
  | mul_X A i ha =>
    rw [map_mul,map_mul,applyAt_X,applyAt_X]
    exact ha.mul (h i)

structure Solves (P : J → Poly (J ⊕ I)) (l : Fin 3) (y : J → ℝ) (g : I → germs 0)
    (z : J → germs 0) : Prop where
  start : ∀ j, evaluate 0 (z j) = y j
  line : ∀ j, Univariate l (z j)
  deriv : ∀ j, Line.grad (z j) l = applyAt (Sum.elim z g) (P j)

lemma solves_of_spec (hg : ∀ k, Univariate l (g k))
    (hz : ∀ j, Spec (stage P l y g) (unknown J I j) (z j)) :
    Solves P l y g z := by
  have hs : ∀ a, Spec (stage P l y g) (base J I a) (Sum.elim z g a) := by
    rintro (j|k)
    · exact hz j
    exact input_spec P y hg k 0
  refine ⟨fun j => (hz j).value.trans (applyAt_X (init l y g) (.inl j)),?_,?_⟩
  · intro j i hi
    have ha := (hz j).diff i
    rw [unknown,spatial,ite_eq_right hi] at ha
    exact ha.unique (by simpa using Spec.int (stage P l y g) 0 0)
  intro j
  have ha := (hz j).diff l
  rw [unknown,spatial,ite_eq_left rfl] at ha
  exact ha.unique (polynomial hs (P j))

theorem exists_solution [Fintype J] [Fintype I] (P : J → Poly (J ⊕ I)) (y : J → ℝ)
    (hg : ∀ k, Univariate l (g k)) : ∃ z, Solves P l y g z := by
  obtain ⟨M,B,hM,hB,h⟩ := uniform P y hg
  have ht (j : J) : ∃ f : germs 0, Spec (stage P l y g) (unknown J I j) f :=
    Cauchy.represent (Cauchy.radius (fun n => h n (.inl j)) hM hB) 0
  choose z hz using ht
  exact ⟨z,solves_of_spec hg hz⟩

end Driven

end Heat.Helmholtz.Rational
