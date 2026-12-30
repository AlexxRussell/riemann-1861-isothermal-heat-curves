module

public import Heat.Helmholtz.DrivenChain

@[expose] public section

/-! Analytic uniqueness for the polynomial system with external input germs. -/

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


lemma Solves.generators (hz : Solves P l y g z) (hg : ∀ k, Univariate l (g k))
    (i : Fin 3) (a : Slots J I) :
    (Realize.ringAt 0).D i (values l z g a) =
      applyAt (values l z g) ((stage P l y g).D i (MvPolynomial.X a)) := by
  rw [spatial]
  by_cases hi : i = l
  · subst i
    rw [ite_eq_left rfl]
    rcases a with j|⟨k,n⟩
    · rw [vector,map_applyAt,restrict_base]
      exact hz.deriv j
    rw [vector,signal,applyAt_X]
    exact (input_succ l g k n).symm
  rw [ite_eq_right hi,map_zero]
  rcases a with j|⟨k,n⟩
  · exact hz.line j i hi
  exact input_univariate hg k n i hi

lemma Solves.horizontal (hz : Solves P l y g z) (hg : ∀ k, Univariate l (g k)) :
    Horizontal (stage P l y g) 0 (applyAt (values l z g)) := by
  refine ⟨?_,?_⟩
  · intro q
    have he : evaluate 0 ∘ values l z g = init l y g := by
      funext a
      rcases a with j|⟨k,n⟩
      · exact hz.start j
      rfl
    rw [map_applyAt,he]
    rfl
  intro i q
  have he := chain (stage P l y g) i (applyAt_X (values l z g)) (hz.generators hg i) q
  rw [applyAt_identity] at he
  exact he

lemma Solves.unique {w : J → germs 0} (hz : Solves P l y g z) (hw : Solves P l y g w)
    (hg : ∀ k, Univariate l (g k)) : z = w := by
  funext j
  have he := ((hz.horizontal hg).spec (unknown J I j)).unique
    ((hw.horizontal hg).spec (unknown J I j))
  rw [unknown,applyAt_X,applyAt_X] at he
  exact he

theorem solve [Fintype J] [Fintype I] (P : J → Poly (J ⊕ I)) (y : J → ℝ)
    (hg : ∀ k, Univariate l (g k)) : ∃! z, Solves P l y g z := by
  obtain ⟨z,hz⟩ := exists_solution P y hg
  exact ⟨z,hz,fun _ hw => hw.unique hz hg⟩

end Driven

end Heat.Helmholtz.Rational
