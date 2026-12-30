module

public import Heat.Helmholtz.ConicTest
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-! Cramer's rule with the individual degrees of the first three rows. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {a b c d : ℕ} {A B D W : Row} {P Q T : RingC}

def minor (A B D : Row) := A ⬝ᵥ (B ⨯₃ D)

lemma minor_cycle (A B D : Row) : minor A B D = minor B D A := triple_product_permutation _ _ _

lemma minor_formula (A B D : Row) :
    minor A B D = A 0*(B 1*D 2-B 2*D 1) + A 1*(B 2*D 0-B 0*D 2) +
      A 2*(B 0*D 1-B 1*D 0) := by
  simp [minor,dotProduct,cross_apply,Fin.sum_univ_three]

lemma cramer (A B D W : Row) :
    minor A B D • W = minor W B D • A + minor W D A • B + minor W A B • D := by
  funext j
  fin_cases j <;> simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,minor_formula] <;> ring!

lemma first_coefficient (A B D : Row) (P Q T : RingC) :
    minor (P • A + Q • B + T • D) B D = P * minor A B D := by
  simp only [minor,add_dotProduct,smul_dotProduct,dot_self_cross,dot_cross_self,
    mul_zero,add_zero,smul_eq_mul]

lemma minor_degree (ha : Bounded a A) (hb : Bounded b B) (hc : Bounded c D) :
    (minor A B D).natDegree ≤ a + (b+c) := by
  have aux (i j k : Fin 3) :
      (A i * (B j*D k - B k*D j)).natDegree ≤ a+(b+c) :=
    deg_mul (ha i) ((natDegree_sub_le _ _).trans
      (max_le (deg_mul (hb j) (hc k)) (deg_mul (hb k) (hc j))))
  rw [minor_formula]
  exact (natDegree_add_le _ _).trans
    (max_le ((natDegree_add_le _ _).trans (max_le (aux ..) (aux ..))) (aux ..))

lemma coefficient_budget (_ha : Bounded a A) (hb : Bounded b B) (hc : Bounded c D)
    (hd : (minor A B D).natDegree = a+(b+c)) (hne : 0 < a)
    (hw : Bounded d (P • A + Q • B + T • D)) (had : a ≤ d) :
    P.natDegree + a ≤ d := by
  by_cases hp : P = 0
  · simpa [hp] using had
  have h : minor A B D ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hd
    omega
  have he := minor_degree hw hb hc
  rw [first_coefficient,natDegree_mul hp h,hd] at he
  omega

end Heat.Helmholtz.Conic
