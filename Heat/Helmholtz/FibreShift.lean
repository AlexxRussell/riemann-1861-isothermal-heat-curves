module

public import Heat.Helmholtz.FibreHilbert
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

/-! Taylor coefficients in one variable, with integer coefficients and no divisions. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

open Polynomial
open MvPolynomial (pderiv)
variable {A : Type*} [CommRing A] [DecidableEq I] {v : I} {Q : Poly I} {T : I → A}

def shift (v : I) : Poly I →+* Polynomial (Poly I) :=
  applyAt (fun j => if j = v then C (MvPolynomial.X j) + X else C (MvPolynomial.X j))

lemma shift_eval (v : I) (Q : Poly I) (T : I → A) (z : A) :
    (Polynomial.map (applyAt T) (shift v Q)).eval z =
      applyAt (Function.update T v (T v + z)) Q := by
  rw [eval_map,←coe_eval₂RingHom,shift,map_applyAt]
  congr 2
  funext j
  by_cases hj : j = v
  · subst j
    simp
  simp [hj]

lemma shift_const (v : I) (j : ℤ) :
    shift v (MvPolynomial.C j) = C (MvPolynomial.C j) := by
  rw [shift,applyAt_C]
  have he : (MvPolynomial.C j : Poly I) = j := by
    simpa only [Int.cast_id] using map_intCast (MvPolynomial.C : ℤ →+* Poly I) j
  rw [he,map_intCast]

lemma shift_base (v : I) (Q : Poly I) : (shift v Q).coeff 0 = Q := by
  induction Q using MvPolynomial.induction_on with
  | C n =>
    rw [shift_const,coeff_C_zero]
  | add f g h k => rw [map_add,coeff_add,h,k]
  | mul_X f j h =>
    rw [map_mul,mul_coeff_zero,h]
    have he : shift v (MvPolynomial.X j) =
        if j = v then C (MvPolynomial.X j) + X else C (MvPolynomial.X j) :=
      applyAt_X _ _
    rw [he]
    split <;> simp

lemma shift_derivative (v : I) (Q : Poly I) (n : ℕ) :
    pderiv v ((shift v Q).coeff n) = (n+1 : Poly I) * (shift v Q).coeff (n+1) := by
  induction Q using MvPolynomial.induction_on generalizing n with
  | C j =>
    rw [shift_const,coeff_C,coeff_C]
    split <;> simp
  | add f g h k =>
    rw [map_add,coeff_add,map_add,h,k,coeff_add,mul_add]
  | mul_X f j h =>
    have he : shift v (MvPolynomial.X j) =
        if j = v then C (MvPolynomial.X j) + X else C (MvPolynomial.X j) :=
      applyAt_X _ _
    rw [map_mul,he]
    split
    · rename_i hj
      subst j
      rw [mul_add]
      cases n with
      | zero =>
        simp only [coeff_add,coeff_mul_C,coeff_mul_X_zero,add_zero,coeff_mul_X,
          MvPolynomial.pderiv_mul,h,MvPolynomial.pderiv_X_self]
        ring
      | succ n =>
        simp only [coeff_add,coeff_mul_C,coeff_mul_X,map_add,MvPolynomial.pderiv_mul,h,
          MvPolynomial.pderiv_X_self,Nat.cast_succ]
        ring
    rename_i hj
    rw [coeff_mul_C,coeff_mul_C,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X_of_ne hj,h]
    ring

end Fibre

end Heat.Helmholtz.Rational
