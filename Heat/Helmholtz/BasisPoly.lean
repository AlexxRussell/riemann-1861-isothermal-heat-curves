module

public import Heat.Helmholtz.BasisFinite

@[expose] public section

/-! A polynomial over a lower subring, represented directly in the ambient polynomial ring. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ODEBasis
open Polynomial
variable {R Ω K : Type*} [CommRing R]
  {X : ℕ → Ω → R} {U : Ultrafilter Ω} {f g : Ω → R} {m n d : ℕ}

variable {S : Subring (Ω → R)} {P Q : Polynomial (Ω → R)}


inductive Below (S : Subring (Ω → R)) : Polynomial (Ω → R) → Prop where
  | scalar {a : Ω → R} : a ∈ S → Below S (C a)
  | X : Below S Polynomial.X
  | add {P Q : Polynomial (Ω → R)} : Below S P → Below S Q → Below S (P+Q)
  | mul {P Q : Polynomial (Ω → R)} : Below S P → Below S Q → Below S (P*Q)

lemma Below.zero : Below S 0 := by
  rw [←map_zero (Polynomial.C : (Ω → R) →+* Polynomial (Ω → R))]
  exact .scalar S.zero_mem

lemma Below.one : Below S 1 := by
  rw [←map_one (Polynomial.C : (Ω → R) →+* Polynomial (Ω → R))]
  exact .scalar S.one_mem

lemma Below.coefficients (hp : Below S P) (k : ℕ) : P.coeff k ∈ S := by
  induction hp generalizing k with
  | scalar h =>
    rw [coeff_C]
    split
    · exact h
    exact S.zero_mem
  | X =>
    rw [coeff_X]
    split
    · exact S.one_mem
    exact S.zero_mem
  | add _ _ ih jh =>
    rw [coeff_add]
    exact S.add_mem (ih _) (jh _)
  | mul _ _ ih jh =>
    rw [coeff_mul]
    exact S.sum_mem fun _ _ => S.mul_mem (ih _) (jh _)

lemma Below.derive (hp : Below S P) : Below S P.derivative := by
  induction hp with
  | scalar _ => rw [derivative_C];exact .zero
  | X => rw [derivative_X];exact .one
  | add _ _ ih jh => rw [map_add];exact ih.add jh
  | mul h k ih jh => rw [derivative_mul];exact (ih.mul k).add (h.mul jh)

lemma Below.at_mem (hp : Below S P) {T : Subring (Ω → R)} (he : S ≤ T)
    (ha : f ∈ T) : P.eval f ∈ T := by
  induction hp with
  | scalar h => rw [eval_C];exact he h
  | X => rw [eval_X];exact ha
  | add _ _ ih jh => rw [eval_add];exact T.add_mem ih jh
  | mul _ _ ih jh => rw [eval_mul];exact T.mul_mem ih jh

lemma write (h : f ∈ Low X (n+1)) :
    ∃ P, Below (Low X n) P ∧ P.eval (X n) = f := by
  apply induct_low (P:=fun a => ∃ P, Below (Low X n) P ∧ P.eval (X n) = a) h
  · exact fun j => ⟨_,.scalar (intCast_mem _ j),eval_C⟩
  · intro i hi
    by_cases he : i = n
    · exact ⟨_,.X,by rw [eval_X,he]⟩
    exact ⟨_,.scalar (coord _ (show i < n by omega)),eval_C⟩
  · rintro _ _ ⟨P,hp,rfl⟩ ⟨Q,hq,rfl⟩
    exact ⟨_,hp.add hq,eval_add⟩
  rintro _ _ ⟨P,hp,rfl⟩ ⟨Q,hq,rfl⟩
  exact ⟨_,hp.mul hq,eval_mul⟩

end ODEBasis

end Heat.Helmholtz.Rational
