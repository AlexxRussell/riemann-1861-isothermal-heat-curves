module

public import Heat.Flows.SpeedLeading
public import Heat.Flows.SpeedRelations

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

/-- Fractions of elements annihilated by iterated differentiation.
Constants for D may still vary in the other directions. -/
def Fraction (D : Derivation ℤ K K) (x : K) :=
  ∃ q : K, q ≠ 0 ∧ FiniteOrder D q ∧ FiniteOrder D (q*x)

namespace Fraction

lemma of_finite (hf : FiniteOrder D x) : Fraction D x :=
  ⟨1,one_ne_zero,.const D.map_one_eq_zero,by rwa [one_mul]⟩

lemma basic (hx : D x = 0) : Fraction D x := of_finite (.const hx)
lemma zero (D : Derivation ℤ K K) : Fraction D 0 := of_finite .zero
lemma one (D : Derivation ℤ K K) : Fraction D 1 := basic D.map_one_eq_zero
lemma two (D : Derivation ℤ K K) : Fraction D 2 := basic (d_two _)

lemma neg (hx : Fraction D x) : Fraction D (-x) := by
  obtain ⟨q,hq,hd,he⟩ := hx
  exact ⟨q,hq,hd,by rw [mul_neg]; exact he.neg⟩

lemma add (hx : Fraction D x) (hy : Fraction D y) : Fraction D (x+y) := by
  obtain ⟨p,hp,hd,he⟩ := hx
  obtain ⟨q,hq,hf,hg⟩ := hy
  refine ⟨p*q,mul_ne_zero hp hq,hd.mul hf,?_⟩
  rw [show p*q*(x+y) = q*(p*x)+p*(q*y) by ring]
  exact (hf.mul he).add (hd.mul hg)

lemma sub (hx : Fraction D x) (hy : Fraction D y) : Fraction D (x-y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma mul (hx : Fraction D x) (hy : Fraction D y) : Fraction D (x*y) := by
  obtain ⟨p,hp,hd,he⟩ := hx
  obtain ⟨q,hq,hf,hg⟩ := hy
  refine ⟨p*q,mul_ne_zero hp hq,hd.mul hf,?_⟩
  rw [show p*q*(x*y) = p*x*(q*y) by ring]
  exact he.mul hg

lemma inv (hx : Fraction D x) : Fraction D x⁻¹ := by
  by_cases hz : x = 0
  · rw [hz,inv_zero]; exact zero _
  obtain ⟨p,hp,hd,he⟩ := hx
  exact ⟨p*x,mul_ne_zero hp hz,he,by rwa [mul_inv_cancel_right₀ hz]⟩

lemma div (hx : Fraction D x) (hy : Fraction D y) : Fraction D (x/y) := by
  simpa only [div_eq_mul_inv] using hx.mul hy.inv

lemma sq (hx : Fraction D x) : Fraction D (x^2) := by
  simpa only [pow_two] using hx.mul hx

lemma derivative (hx : Fraction D x) : Fraction D (D x) := by
  obtain ⟨p,hp,hd,he⟩ := hx
  refine ⟨p*p,mul_ne_zero hp hp,hd.mul hd,?_⟩
  rw [show p*p*D x = p*D (p*x) + -(D p*(p*x)) by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]; ring]
  exact (hd.mul he.derivative).add (hd.derivative.mul he).neg

end Fraction

end TranslationODE
end Heat.Flows
