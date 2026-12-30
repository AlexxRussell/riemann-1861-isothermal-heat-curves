module

public import Heat.Flows.SpeedLimits

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

lemma Reg.zero (T : Derivation ℤ K K) (u : K) : Reg T u 0 0 := .basic (map_zero T)
lemma Reg.one (T : Derivation ℤ K K) (u : K) : Reg T u 1 1 := .basic T.map_one_eq_zero
lemma Reg.nat (T : Derivation ℤ K K) (u : K) (n : ℕ) : Reg T u n n := .basic (T.map_natCast _)
lemma Reg.two (T : Derivation ℤ K K) (u : K) : Reg T u 2 2 := by simpa using nat T u 2
lemma Reg.sq (h : Reg T u x a) : Reg T u (x^2) (a^2) := by
  simpa only [pow_two] using h.mul h
lemma Reg.erase (h : Reg T u x a) : Reg T u (u*x) 0 := by
  simpa only [zero_mul] using (Reg.param (T := T) (u := u)).mul h

/-- An affine expression with coefficients regular in u and their two limits. -/
def First (T : Derivation ℤ K K) (u p x a b : K) :=
  ∃ q s, Reg T u q a ∧ Reg T u s b ∧ x = q + s*p

/-- A quadratic expression with regular coefficients. -/
def Second (T : Derivation ℤ K K) (u p x a b c : K) :=
  ∃ q s t, Reg T u q a ∧ Reg T u s b ∧ Reg T u t c ∧ x = q + s*p + t*p^2

/-- A cubic expression with regular coefficients. -/
def Third (T : Derivation ℤ K K) (u p x a b c l : K) :=
  ∃ q s t v, Reg T u q a ∧ Reg T u s b ∧ Reg T u t c ∧ Reg T u v l ∧
    x = q + s*p + t*p^2 + v*p^3

end Speed
end Heat.Flows
