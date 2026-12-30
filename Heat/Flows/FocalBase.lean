module

public import Heat.Flows.SpeedRelations
public import Heat.Flows.SpeedLeading

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

/-- Normal, transverse and fibre derivatives. The first two commute
on coefficients constant along a fibre. -/
structure Base (K : Type*) [Field K] where
  R : Derivation ℤ K K
  D : Derivation ℤ K K
  T : Derivation ℤ K K
  preserveR : ∀ x, T x = 0 → T (R x) = 0
  preserveD : ∀ x, T x = 0 → T (D x) = 0
  comm : ∀ x, T x = 0 → R (D x) = D (R x)

variable {P : Base K} {t u v x y z a b c k : K}

/-- Rational expressions in t regular at zero. The constants may
depend on the transverse label. The second argument is the value at zero. -/
inductive Val (P : Base K) (t : K) : K → K → Prop
  | const {a : K} (ha : P.R a = 0) (ht : P.T a = 0) : Val P t a a
  | param : Val P t t 0
  | add {x y a b : K} : Val P t x a → Val P t y b → Val P t (x+y) (a+b)
  | mul {x y a b : K} : Val P t x a → Val P t y b → Val P t (x*y) (a*b)
  | neg {x a : K} : Val P t x a → Val P t (-x) (-a)
  | inv {x a : K} : Val P t x a → a ≠ 0 → Val P t x⁻¹ a⁻¹

namespace Val

lemma zero (P : Base K) (t : K) : Val P t 0 0 := .const (map_zero _) (map_zero _)
lemma one (P : Base K) (t : K) : Val P t 1 1 :=
  .const P.R.map_one_eq_zero P.T.map_one_eq_zero
lemma two (P : Base K) (t : K) : Val P t 2 2 := .const (d_two _) (d_two _)

lemma sub (h : Val P t x a) (g : Val P t y b) : Val P t (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma div (h : Val P t x a) (g : Val P t y b) (hb : b ≠ 0) : Val P t (x/y) (a/b) := by
  simpa only [div_eq_mul_inv] using h.mul (g.inv hb)

lemma sq (h : Val P t x a) : Val P t (x^2) (a^2) := by
  simpa only [pow_two] using h.mul h

lemma raised (h : Val P t x a) : Val P t (t*x) 0 := by
  simpa only [zero_mul] using (Val.param (P := P) (t := t)).mul h

lemma congr (h : Val P t x a) (e : x = y) (f : a = b) : Val P t y b := e ▸ f ▸ h

end Val

end Focal
end Heat.Flows
