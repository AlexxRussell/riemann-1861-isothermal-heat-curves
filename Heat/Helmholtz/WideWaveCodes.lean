module

public import Heat.Helmholtz.WideWaveLayer
public import Mathlib.Algebra.DualNumber

@[expose] public section

/-! A dual-number polynomial records the principal row and its directional derivative on the null conic. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Null (diff)
open Conic (coord coord_degree)
variable {F G a b : germs p} {V W : Fin 3 → germs p}

abbrev Coef := DualNumber RingC

def scalar (a : germs p) : RingC := C (Line.ev a)

def linear (V : Fin 3 → germs p) : RingC := ∑ i, scalar (V i)*coord i

def mark (a : germs p) : Coef := (scalar a,linear (Line.grad a))

def plain (P : RingC) : Coef := (P,0)

lemma fst_times (X Y : Coef) : (X*Y).fst = X.fst*Y.fst := rfl

lemma snd_times (X Y : Coef) : (X*Y).snd = X.fst*Y.snd+X.snd*Y.fst :=
  DualNumber.snd_mul X Y

lemma fst_plain (P : RingC) : (plain P).fst = P := rfl

lemma snd_plain (P : RingC) : (plain P).snd = 0 := rfl

lemma fst_mark (a : germs p) : (mark a).fst = scalar a := rfl

lemma snd_mark (a : germs p) : (mark a).snd = linear (Line.grad a) := rfl

def coded (V : Fin 3 → germs p) : Coef := ∑ i, mark (V i) * plain (coord i)

lemma coded_fst (V : Fin 3 → germs p) : (coded V).fst = linear V := by
  rw [coded,linear,Fin.sum_univ_three,Fin.sum_univ_three]
  rfl

lemma coded_snd (V : Fin 3 → germs p) :
    (coded V).snd = ∑ i, linear (Line.grad (V i))*coord i := by
  rw [coded,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [TrivSqZeroExt.snd_add,snd_times,snd_plain,fst_plain,snd_mark,
    mul_zero,zero_add]

lemma linear_bound (V : Fin 3 → germs p) : (linear V).natDegree ≤ 2 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (deg_mul
    (show (scalar (V i)).natDegree ≤ 0 by simp [scalar]) (coord_degree i)).trans (by decide)

lemma coded_bound (V : Fin 3 → germs p) : (coded V).snd.natDegree ≤ 4 := by
  rw [coded_snd]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => deg_mul (linear_bound _) (coord_degree _)

def act (u v : germs p) (P X Y : RingC) := Conic.form 6 u (P*X) + Conic.form 6 v (P*Y)

structure Symbol (u v : germs p) (n : ℕ) (F : germs p) (X Y : Coef) : Prop extends Layer n F where
  value : ∀ P : RingC, P.natDegree ≤ 2*(n+1) →
    Conic.form (n+1) F P = act u v P X.fst Y.fst
  shift : ∀ P : RingC, P.natDegree ≤ 2*n →
    Conic.form n (Line.lap F) P = 2*act u v P X.snd Y.snd

end WideWave

end Heat.Helmholtz.Rational
