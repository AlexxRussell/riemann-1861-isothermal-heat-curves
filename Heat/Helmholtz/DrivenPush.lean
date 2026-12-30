module

public import Heat.Helmholtz.DrivenIdentity

@[expose] public section

/-! Symbolic directional differentiation through prescribed polynomial substitutions. -/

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

open Realize (ringAt)

lemma exists_push (u v : J → Poly I) (q : Poly J) : ∃ p : Poly I,
    ∀ (l : Fin 3) (a : J → germs 0) (b : I → germs 0),
      (∀ j, a j = applyAt b (u j)) → (∀ j, (ringAt 0).D l (a j) = applyAt b (v j)) →
      (ringAt 0).D l (applyAt a q) = applyAt b p := by
  induction q using MvPolynomial.induction_on with
  | C j => exact ⟨0,fun _ _ _ _ _ => by rw [applyAt_C,Space.constant,map_zero]⟩
  | add A B ha hb =>
    obtain ⟨S,hs⟩ := ha
    obtain ⟨T,ht⟩ := hb
    refine ⟨S+T,fun l a b h d => ?_⟩
    rw [map_add,map_add,map_add,hs _ _ _ h d,ht _ _ _ h d]
  | mul_X A j ha =>
    obtain ⟨S,hs⟩ := ha
    refine ⟨S * u j + applyAt u A * v j,fun l a b h d => ?_⟩
    have he : applyAt b (applyAt u A) = applyAt a A := by
      rw [map_applyAt,show applyAt b ∘ u = a from (funext h).symm]
    rw [map_mul,applyAt_X,Space.mul,hs _ _ _ h d,d,h,map_add,
      map_mul (applyAt b),map_mul (applyAt b),he]

def push (u v : J → Poly I) (q : Poly J) := Classical.choose (exists_push u v q)

lemma push_apply (u v : J → Poly I) (q : Poly J)
    (a : J → germs 0) (b : I → germs 0)
    (h : ∀ j, a j = applyAt b (u j))
    (d : ∀ j, (ringAt 0).D l (a j) = applyAt b (v j)) :
    (ringAt 0).D l (applyAt a q) = applyAt b (push u v q) :=
  Classical.choose_spec (exists_push u v q) l a b h d

end Driven

end Heat.Helmholtz.Rational
