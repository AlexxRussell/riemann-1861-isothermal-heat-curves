module

public import Heat.Helmholtz.DrivenRealize

@[expose] public section

/-! It suffices to check the differential equations on polynomial generators. -/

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


lemma chain {A : Type*} [CommRing A] (E : Space A) (i : Fin 3)
    {u : J → germs 0} {v : J → A} {φ : A →+* germs 0}
    (hu : ∀ j, φ (v j) = u j)
    (hd : ∀ j, (Realize.ringAt 0).D i (u j) = φ (E.D i (v j))) (q : Poly J) :
    (Realize.ringAt 0).D i (applyAt u q) = φ (E.D i (applyAt v q)) := by
  have he (p : Poly J) : φ (applyAt v p) = applyAt u p := by
    rw [map_applyAt,show φ ∘ v = u from funext hu]
  induction q using MvPolynomial.induction_on with
  | C j => rw [applyAt_C,applyAt_C,Space.constant,Space.constant,map_zero]
  | add A B ha hb =>
    rw [map_add,map_add,map_add,map_add,map_add,ha,hb]
  | mul_X A j ha =>
    rw [map_mul (applyAt u),map_mul (applyAt v),applyAt_X,applyAt_X,Space.mul,Space.mul,map_add,
      map_mul,map_mul,hu,he,ha,hd]

lemma applyAt_identity (q : Poly J) : applyAt MvPolynomial.X q = q := by
  induction q using MvPolynomial.induction_on with
  | C j => rw [applyAt_C];simpa only [Int.cast_id] using (map_intCast (MvPolynomial.C : ℤ →+* Poly J) j).symm
  | add A B ha hb => rw [map_add,ha,hb]
  | mul_X A j ha => rw [map_mul,applyAt_X,ha]

def values (l : Fin 3) (z : J → germs 0) (g : I → germs 0) : Slots J I → germs 0 :=
  Sum.elim z (fun a => input l g a.1 a.2)

lemma restrict_base (l : Fin 3) (z : J → germs 0) (g : I → germs 0) :
    applyAt (values l z g) ∘ base J I = Sum.elim z g := by
  funext a
  rcases a with j|k
  · exact applyAt_X (values l z g) (.inl j)
  exact applyAt_X (values l z g) (.inr (k,0))

end Driven

end Heat.Helmholtz.Rational
