module

public import Heat.Normal.Calculus
public import Mathlib.Algebra.MvPolynomial.Monad

@[expose] public section

/-! Orthogonal changes of variables, projection quadrics and their Jordan products. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

abbrev Mat (K : Type) := Matrix Ix Ix K

variable {K : Type} [CommRing K]

def Sym (A : Mat K) : Prop := ∀ i j, A i j = A j i

def Orth (A : Mat K) : Prop := A * Aᵀ = 1

def Proj (A : Mat K) : Prop := Sym A ∧ A*A = A

def tr (A : Mat K) : K := A 0 0 + A 1 1 + A 2 2

def lin (A : Mat K) (i : Ix) : P K := ∑ j, C (A i j) * X j

def Q (A : Mat K) : P K := ∑ i, X i * lin A i

def rotate (A : Mat K) : P K →ₐ[K] P K := MvPolynomial.aeval (lin A)

lemma dlin (A : Mat K) (i j : Ix) : pderiv j (lin A i) = C (A i j) := by
  simp [lin, pderiv_X, Pi.single_apply]

lemma dQ (A : Mat K) (hA : Sym A) (i : Ix) :
    pderiv i (Q A) = 2 * lin A i := by
  simp only [Q, map_sum, pderiv_mul, Finset.sum_add_distrib, dlin]
  have h₁ : ∑ j, pderiv i (X j : P K) * lin A j = lin A i := by
    simp [pderiv_X, Pi.single_apply]
  rw [h₁, two_mul, add_right_inj]
  apply Finset.sum_congr rfl
  intro j _
  rw [hA j i, mul_comm]

lemma LQ (A : Mat K) (hA : Sym A) : L (Q A) = C (2 * tr A) := by
  have d (i : Ix) : pderiv i (pderiv i (Q A)) = 2 * C (A i i) := by
    rw [dQ A hA, two_mul, map_add, dlin, two_mul]
  simp only [L, d, tr, map_mul, map_add, map_ofNat]
  ring

lemma Q_add (A B : Mat K) : Q (A+B) = Q A + Q B := by
  simp only [Q, lin, Matrix.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib]

lemma Q_scale (c : K) (A : Mat K) : Q (c • A) = C c * Q A := by
  simp only [Q, lin, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma GQ (A B : Mat K) (hA : Sym A) (hB : Sym B) :
    G (Q A) (Q B) = 4 * Q (A*B) := by
  simp only [G, dQ A hA, dQ B hB]
  simp only [Q, lin, Matrix.mul_apply, Fin.sum_univ_three,
    map_mul, map_add, hA 1 0, hA 2 0, hA 2 1]
  ring

lemma GProj (A : Mat K) (h : Proj A) : G (Q A) (Q A) = 4 * Q A := by
  rw [GQ A A h.1 h.1, h.2]

lemma d_rotate (A : Mat K) (p : P K) (i : Ix) :
    pderiv i (rotate A p) = ∑ j, C (A j i) * rotate A (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [rotate]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have hx : rotate A (X k) = lin A k := MvPolynomial.aeval_X _ _
    rw [map_mul, pderiv_mul, hp, hx, dlin]
    simp only [pderiv_mul, map_add, map_mul, hx, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp [pderiv_X, Pi.single_apply, apply_ite, mul_comm]

lemma L_sum (p : P K) : L p = ∑ i, pderiv i (pderiv i p) := by
  rw [Fin.sum_univ_three]; rfl

lemma L_rotate (A : Mat K) (h : Orth A) (p : P K) :
    L (rotate A p) = rotate A (L p) := by
  have ho (j k : Ix) : (∑ i, C (A j i) * C (A k i) : P K) =
      if j = k then 1 else 0 := by
    have he : (A*Aᵀ) j k = (1 : Mat K) j k := by rw [h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at he
    simp only [← map_mul, ← map_sum, he]
    split <;> simp
  simp only [L_sum, d_rotate, map_sum, pderiv_C_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ho]
  simp

def rows (p q r : P K) : Mat (P K) :=
  Matrix.of ![fun i => pderiv i p, fun i => pderiv i q, fun i => pderiv i r]

lemma J_det (p q r : P K) : J p q r = (rows p q r).det := by
  rw [Matrix.det_fin_three]
  simp [J, rows]
  ring

lemma J_rotate (A : Mat K) (p q r : P K) :
    J (rotate A p) (rotate A q) (rotate A r) =
      rotate A (J p q r) * (A.map (C : K →+* P K)).det := by
  have e : rows (rotate A p) (rotate A q) (rotate A r) =
      (rows p q r).map (rotate A) * A.map (C : K →+* P K) := by
    ext i j : 1
    fin_cases i <;> simp [rows, Matrix.mul_apply, d_rotate, mul_comm]
  rw [J_det, e, Matrix.det_mul]
  congr 1
  simp [Matrix.det_fin_three, J, rows]
  ring

theorem Admissible.rotate_by {v : P K} (hv : Admissible v) (A : Mat K)
    (hA : Orth A) : Admissible (rotate A v) := by
  unfold Admissible at *
  rw [L_rotate A hA, L_rotate A hA, J_rotate, hv, map_zero, zero_mul]

end Heat.Normal
