module

public import Heat.Helmholtz.InverseSeed
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-! Truncating coefficients of the spatial generating polynomials commutes with all parameter derivatives. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open ScalarJet (c_parts lift_small c_lower c_zero c_divide c_product c_eval implicit critical)
variable {p : Point} {G H : Fin 3 → germs p} {s : Sheet G} {t : Sheet H}
  {f g m l a b : germs p} {n k d : ℕ} {A B : Bin p} {u v w : GA p} {z : ℂ}


abbrev QuotJet (p : Point) (n : ℕ) := GA p ⧸ cvanish p n

def tr (p : Point) (n : ℕ) : GA p →+* QuotJet p n := Ideal.Quotient.mk _

def trunc (p : Point) (n : ℕ) : Bin p →+* Polynomial (QuotJet p n) :=
  Polynomial.mapRingHom (tr p n)

lemma tr_eq : tr p n u = tr p n v ↔ u-v ∈ cvanish p n := Ideal.Quotient.eq
lemma tr_zero : tr p n u = 0 ↔ u ∈ cvanish p n := Ideal.Quotient.eq_zero_iff_mem

lemma tr_eval (n : ℕ) (A : Bin p) (w : GA p) :
    tr p n (A.eval w) = (trunc p n A).eval (tr p n w) := (eval_map_apply _ _).symm

lemma tr_deriv (n : ℕ) (A : Bin p) :
    trunc p n A.derivative = (trunc p n A).derivative := (derivative_map _ _).symm

lemma tr_reduce (he : trunc p n A = trunc p n B) (w : GA p) :
    A.eval w - B.eval w ∈ cvanish p n := by
  rw [←tr_eq,tr_eval,tr_eval,he]

lemma tr_read (h : tr p n u = tr p n v) : read p u = read p v := by
  have hh := c_parts.mp (tr_eq.mp h)
  apply Complex.ext
  · rw [ScalarJet.read_re,ScalarJet.read_re,←sub_eq_zero,←map_sub,←QuadraticAlgebra.re_sub]
    exact eval_zero hh.1
  rw [ScalarJet.read_im,ScalarJet.read_im,←sub_eq_zero,←map_sub,←QuadraticAlgebra.im_sub]
  exact eval_zero hh.2

lemma trunc_read (h : trunc p n A = trunc p n B) : A.map (read p) = B.map (read p) := by
  ext i
  rw [coeff_map,coeff_map]
  apply tr_read (n := n)
  rw [←coeff_map,←coeff_map]
  change (trunc p n A).coeff i = (trunc p n B).coeff i
  rw [h]

lemma column_sub (k : ℕ) (a b : germs p) :
    column k (a-b) = column k a - column k b := by
  induction k generalizing a b with
  | zero => simp [column]
  | succ k ih => simp only [column,diff_sub,ih,sub_mul,Finset.sum_sub_distrib]

lemma col_zero (h : f ∈ vanish p (n+k)) : trunc p n (column k f) = 0 := by
  induction k generalizing f with
  | zero =>
    change f ∈ vanish p n at h
    change (C (lift p f)).map (tr p n) = _
    rw [Polynomial.map_C,tr_zero.mpr (lift_small h),map_zero]
  | succ k ih =>
    rw [column,map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul,ih (lower h _),zero_mul]

lemma col_eq (h : f-g ∈ vanish p (n+k)) :
    trunc p n (column k f) = trunc p n (column k g) := by
  rw [←sub_eq_zero,←map_sub,←column_sub]
  exact col_zero h

lemma bend_eq (hm : a-m ∈ vanish p (n+2)) (hl : b-l ∈ vanish p (n+2)) :
    trunc p n (bend a b) = trunc p n (bend m l) := by
  rw [bend,bend,map_sub,map_sub,map_mul,map_mul,map_mul,map_mul,
    col_eq hm,col_eq hl,col_eq (down hm),col_eq (down hl)]

end Heat.Helmholtz.Invertible
