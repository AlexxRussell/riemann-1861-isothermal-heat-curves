module

public import Heat.Flows.Geometry
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Shift
open Polynomial

variable {K : Type*} [CommRing K] {d : Derivation ℤ K K} {P Q S : K[X]} {f g : ℕ → K}

/-- The shift on sequences of successive time derivatives fixes the
spatial coefficients. -/
def step (K : Type*) [CommRing K] : Module.End K (ℕ → K) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act (P : K[X]) (f : ℕ → K) : ℕ → K := aeval (step K) P f

def diff (d : Derivation ℤ K K) (f : ℕ → K) : ℕ → K := d ∘ f

def coeffDiff (d : Derivation ℤ K K) : Derivation ℤ K[X] K[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

@[simp] lemma dc (d : Derivation ℤ K K) (x : K) : coeffDiff d (C x) = C (d x) := by
  simp [coeffDiff]

@[simp] lemma dx (d : Derivation ℤ K K) : coeffDiff d X = 0 := by
  rw [←monomial_one_one_eq_X]
  simp [coeffDiff]

lemma coefficient (d : Derivation ℤ K K) (P : K[X]) (n : ℕ) :
    (coeffDiff d P).coeff n = d (P.coeff n) := rfl

@[simp] lemma zero_left (f : ℕ → K) : act 0 f = 0 := by simp [act]
@[simp] lemma zero_right (P : K[X]) : act P 0 = 0 := by simp [act]
@[simp] lemma one (f : ℕ → K) : act 1 f = f := by simp [act]
@[simp] lemma X_apply (f : ℕ → K) : act X f = step K f := by simp [act]
@[simp] lemma C_apply (x : K) (f : ℕ → K) : act (C x) f = x • f := by
  simp [act,Algebra.algebraMap_eq_smul_one]

lemma mul (P Q : K[X]) (f : ℕ → K) : act (P * Q) f = act P (act Q f) := by
  rw [act,map_mul]; rfl

lemma commute (P Q : K[X]) (f : ℕ → K) : act P (act Q f) = act Q (act P f) := by
  rw [←mul,mul_comm,mul]

lemma add (P Q : K[X]) (f : ℕ → K) : act (P + Q) f = act P f + act Q f := by
  simp [act]

lemma add_right (P : K[X]) (f g : ℕ → K) : act P (f + g) = act P f + act P g :=
  map_add (aeval (step K) P) f g

lemma linear (P : K[X]) (c : K) (f : ℕ → K) : act P (c • f) = c • act P f :=
  map_smul (aeval (step K) P) c f

@[simp] lemma diff_zero (d : Derivation ℤ K K) : diff d 0 = 0 := by
  ext; simp [diff]
lemma diff_add (d : Derivation ℤ K K) (f g : ℕ → K) :
    diff d (f+g) = diff d f + diff d g := by ext; simp [diff]

lemma diff_smul (d : Derivation ℤ K K) (a : K) (f : ℕ → K) :
    diff d (a • f) = d a • f + a • diff d f := by
  ext; simp [diff,Derivation.leibniz,mul_comm,add_comm]

lemma diff_step (d : Derivation ℤ K K) (f : ℕ → K) :
    diff d (step K f) = step K (diff d f) := rfl

lemma coeff_mul (d : Derivation ℤ K K) (P Q : K[X]) :
    coeffDiff d (P * Q) = coeffDiff d P * Q + P * coeffDiff d Q := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm Q]


theorem leibniz (d : Derivation ℤ K K) (P : K[X]) (f : ℕ → K) :
    diff d (act P f) = act (coeffDiff d P) f + act P (diff d f) := by
  induction P using Polynomial.induction_on with
  | C a => simp [diff_smul]
  | add P Q hp hq =>
    rw [add,diff_add,hp,hq,map_add,add,add]
    abel
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc,mul_comm (C a * X^n) X,coeff_mul,dx,zero_mul,zero_add,
      mul X,mul X,mul X,X_apply,X_apply,X_apply,diff_step,ih,map_add]

end Shift

end Heat.Flows
