module

public import Heat.Helmholtz.ConicResidual
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

/-! A translated reciprocal change of the null-conic parameter preserves all row degree bounds. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {p : Point} {n m d : ℕ} {a z : ℂ} {P Q : RingC}

def flipAt (n : ℕ) : RingC →ₗ[ℂ] RingC where
  toFun := Polynomial.reflect n
  map_add' P Q := reflect_add P Q n
  map_smul' r P := by
    rw [RingHom.id_apply,smul_eq_C_mul,smul_eq_C_mul,reflect_C_mul]

def turn (a : ℂ) (n : ℕ) := (flipAt n).comp (Polynomial.taylor a)

def undo (a : ℂ) (n : ℕ) := (Polynomial.taylor (-a)).comp (flipAt n)

lemma turn_apply (a : ℂ) (n : ℕ) (P : RingC) :
    turn a n P = Polynomial.reflect n (Polynomial.taylor a P) := rfl

lemma undo_apply (a : ℂ) (n : ℕ) (P : RingC) :
    undo a n P = Polynomial.taylor (-a) (Polynomial.reflect n P) := rfl

lemma undo_turn (a : ℂ) (n : ℕ) (P : RingC) : undo a n (turn a n P) = P := by
  rw [undo_apply,turn_apply,reflect_reflect,taylor_taylor,neg_add_cancel,taylor_zero]

lemma turn_undo (a : ℂ) (n : ℕ) (P : RingC) : turn a n (undo a n P) = P := by
  rw [undo_apply,turn_apply,taylor_taylor,add_neg_cancel,taylor_zero,reflect_reflect]

lemma turn_deg (a : ℂ) (hp : P.natDegree ≤ n) : (turn a n P).natDegree ≤ n := by
  rw [turn_apply]
  exact natDegree_reflect_le.trans (max_le (le_refl _) (by rwa [natDegree_taylor]))

lemma undo_deg (a : ℂ) (hp : P.natDegree ≤ n) : (undo a n P).natDegree ≤ n := by
  rw [undo_apply,natDegree_taylor]
  exact natDegree_reflect_le.trans (max_le (le_refl _) hp)

lemma turn_mul (a : ℂ) (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ m) :
    turn a (n+m) (P*Q) = turn a n P * turn a m Q := by
  rw [turn_apply,turn_apply,turn_apply,taylor_mul,reflect_mul _ _
    (by rwa [natDegree_taylor]) (by rwa [natDegree_taylor])]

lemma undo_mul (a : ℂ) (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ m) :
    undo a (n+m) (P*Q) = undo a n P * undo a m Q := by
  rw [undo_apply,undo_apply,undo_apply,reflect_mul _ _ hp hq,taylor_mul]

lemma turn_degree (hp : P.natDegree ≤ n) (ha : P.eval a ≠ 0) :
    (turn a n P).natDegree = n := by
  apply le_antisymm (turn_deg a hp)
  apply le_natDegree_of_mem_supp
  rw [mem_support_iff,turn_apply,coeff_reflect,revAt_le (le_refl _),Nat.sub_self,taylor_coeff_zero]
  exact ha

lemma turn_zero (a : ℂ) (P : RingC) (hp : P.natDegree = n) :
    (turn a n P).eval 0 = P.leadingCoeff := by
  subst n
  rw [turn_apply,← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero,coeff_taylor_natDegree]

lemma turn_ne (hp : P.natDegree ≤ n) (hz : z ≠ 0)
    (ha : P.eval (z⁻¹ + a) ≠ 0) : (turn a n P).eval z ≠ 0 := by
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have he := eval₂_reflect_eq_zero_iff (RingHom.id ℂ) z⁻¹ n (Polynomial.taylor a P)
    (by rwa [natDegree_taylor])
  rw [turn_apply]
  rw [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id,taylor_eval] at he
  exact mt he.mp ha

end Heat.Helmholtz.Conic
