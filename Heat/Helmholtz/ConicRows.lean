module

public import Heat.Helmholtz.ConicChart

@[expose] public section

/-! Seven homogeneous determinant rows on the affine null-conic chart. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


universe u
variable {p : Point} {d n k : ℕ} {ι : Type u} {P Q : RingC}

def lowerRow (B : ι × Fin 3 → RingC) (i : ι) :=
  ∑ j, B (i,j) * coord j

def bump : ℕ → {ι : Type u} → (ι → germs p) → ι → RingC
  | 0, _, A, i => C (ev (A i))
  | k+1, _, A, i => lowerRow (bump k (expand A)) i

def principal (A : ι × Fin 3 → germs p) (k : ℕ) : ι → RingC := lowerRow (bump k A)

def Bounded (n : ℕ) (R : ι → RingC) : Prop := ∀ i, (R i).natDegree ≤ n

lemma deg_mul (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ n) :
    (P*Q).natDegree ≤ d+n := natDegree_mul_le.trans (Nat.add_le_add hp hq)

lemma coord_degree (j : Fin 3) : (coord j).natDegree ≤ 2 := by
  fin_cases j
  · apply (natDegree_mul_le.trans _)
    rw [natDegree_C,zero_add]
    exact (natDegree_sub_le _ _).trans (by simp)
  · apply (natDegree_mul_le.trans _)
    rw [natDegree_C,zero_add]
    exact (natDegree_add_le _ _).trans (by simp)
  change (Polynomial.X : RingC).natDegree ≤ 2
  simp

lemma lower_degree {R : ι × Fin 3 → RingC} (h : Bounded n R) :
    Bounded (n+2) (lowerRow R) := by
  intro i
  exact natDegree_sum_le_of_forall_le _ (fun j => R (i,j)*coord j) (fun j _ => deg_mul (h (i,j)) (coord_degree j))

lemma bump_degree (A : ι → germs p) (k : ℕ) : Bounded (2*k) (bump k A) := by
  induction k generalizing ι with
  | zero => intro i; simp [bump]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega]
    exact lower_degree (ih (expand A))

lemma principal_degree (A : ι × Fin 3 → germs p) (k : ℕ) :
    Bounded (2*(k+1)) (principal A k) := by
  rw [show 2*(k+1) = 2*k+2 by omega]
  exact lower_degree (bump_degree A k)

end Heat.Helmholtz.Conic
