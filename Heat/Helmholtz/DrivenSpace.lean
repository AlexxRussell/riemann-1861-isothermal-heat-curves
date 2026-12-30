module

public import Heat.Helmholtz.RayFiniteInput
public import Mathlib.Algebra.MvPolynomial.Derivation

@[expose] public section

/-! The free polynomial differential ring of a finite system driven by analytic inputs. -/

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


abbrev Slots (J I : Type) := J ⊕ I × ℕ

def unknown (J I : Type) (j : J) : Poly (Slots J I) := MvPolynomial.X (.inl j)
def signal (J I : Type) (i : I) (n : ℕ) : Poly (Slots J I) := MvPolynomial.X (.inr (i,n))

def base (J I : Type) : J ⊕ I → Poly (Slots J I) :=
  Sum.elim (unknown J I) (fun i => signal J I i 0)

def vector (P : J → Poly (J ⊕ I)) : Slots J I → Poly (Slots J I)
  | .inl j => applyAt (base J I) (P j)
  | .inr (i,n) => signal J I i (n+1)

def derive (P : J → Poly (J ⊕ I)) : Derivation ℤ (Poly (Slots J I)) (Poly (Slots J I)) :=
  MvPolynomial.mkDerivation ℤ (vector P)

def init (l : Fin 3) (y : J → ℝ) (g : I → germs 0) : Slots J I → ℝ
  | .inl j => y j
  | .inr (i,n) => evaluate 0 ((Ray.ordinary 0 l).act^[n] (g i))

def stage (P : J → Poly (J ⊕ I)) (l : Fin 3) (y : J → ℝ) (g : I → germs 0) :
    Space (Poly (Slots J I)) where
  χ := applyAt (init l y g)
  D := fun i => if i = l then (derive P).toAddMonoidHom else 0
  mul := by
    intro i a b
    by_cases hi : i = l
    · simp [hi,Derivation.leibniz,smul_eq_mul,mul_comm,add_comm]
    simp [hi]
  commute := by
    intro i j a
    by_cases hi : i = l <;> by_cases hj : j = l <;> simp [hi,hj]

lemma spatial (P : J → Poly (J ⊕ I)) (l : Fin 3) (y : J → ℝ) (g : I → germs 0)
    (i : Fin 3) (j : Slots J I) :
    (stage P l y g).D i (MvPolynomial.X j) = if i = l then vector P j else 0 := by
  by_cases hi : i = l <;> simp [stage,hi,derive]

lemma shift (P : J → Poly (J ⊕ I)) (l : Fin 3) (y : J → ℝ) (g : I → germs 0)
    (i : Fin 3) (k : I) (n : ℕ) :
    (stage P l y g).D i (signal J I k n) = if i = l then signal J I k (n+1) else 0 :=
  spatial P l y g i (.inr (k,n))

end Driven

end Heat.Helmholtz.Rational
