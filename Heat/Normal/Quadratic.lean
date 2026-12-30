module

public import Heat.Normal.Harmonics
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Recovering an orthogonal projector from the exceptional quartic identity. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

def Hess (f : Poly) : Mat ℝ :=
  Matrix.of fun i j => (pderiv j (pderiv i f)).coeff 0 / 2

theorem Hess_sym (f : Poly) : Sym (Hess f) := by
  intro i j
  simp only [Hess, Matrix.of_apply, Heat.mixed i j f]

lemma homogeneous_lin {K : Type} [CommRing K] (A : Mat K) (i : Ix) :
    (lin A i).IsHomogeneous 1 := by
  rw [lin, Fin.sum_univ_three]
  exact (((isHomogeneous_X K _).C_mul _).add
    ((isHomogeneous_X K _).C_mul _)).add ((isHomogeneous_X K _).C_mul _)

lemma homogeneous_Q {K : Type} [CommRing K] (A : Mat K) : (Q A).IsHomogeneous 2 := by
  have h := homogeneous_lin A
  rw [Q, Fin.sum_univ_three]
  exact (((isHomogeneous_X K _).mul (h _)).add
    ((isHomogeneous_X K _).mul (h _))).add ((isHomogeneous_X K _).mul (h _))

lemma Hess_lin {f : Poly} (hf : f.IsHomogeneous 2) (i : Ix) :
    2 * lin (Hess f) i = pderiv i f := by
  have h : (pderiv i f).IsHomogeneous 1 := hf.pderiv
  have e := h.sum_X_mul_pderiv
  rw [one_smul] at e
  refine Eq.trans ?_ e
  rw [lin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hc : (pderiv j (pderiv i f)).IsHomogeneous 0 := h.pderiv
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hc
  simp only [Hess, Matrix.of_apply]
  rw [← mul_assoc, ← map_ofNat (C : ℝ →+* Poly) 2, ← map_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← hc, mul_comm]

theorem Q_Hess {f : Poly} (hf : f.IsHomogeneous 2) : Q (Hess f) = f := by
  have e := hf.sum_X_mul_pderiv
  rw [two_smul] at e
  have h : 2 * Q (Hess f) = f + f := by
    refine Eq.trans ?_ e
    rw [Q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, Hess_lin hf]
  exact mul_left_cancel₀ (by norm_num : (2:Poly) ≠ 0) (h.trans (two_mul _).symm)

lemma d2Q (M : Mat ℝ) (hM : Sym M) (i j : Ix) :
    pderiv j (pderiv i (Q M)) = 2 * C (M i j) := by
  rw [dQ M hM, two_mul, map_add, dlin, two_mul]

theorem Q_inj {M N : Mat ℝ} (hM : Sym M) (hN : Sym N) (e : Q M = Q N) : M = N := by
  ext i j
  have h := congrArg (fun p : Poly => pderiv j (pderiv i p)) e
  rw [d2Q M hM, d2Q N hN] at h
  exact C_injective Ix ℝ (mul_left_cancel₀ (by norm_num : (2:Poly) ≠ 0) h)

lemma Sym.square {A : Mat ℝ} (hA : Sym A) : Sym (A*A) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [hA i k, hA k j, mul_comm]

lemma Sym.scale {A : Mat ℝ} (hA : Sym A) (k : ℝ) : Sym (k • A) := by
  intro i j
  rw [Matrix.smul_apply, Matrix.smul_apply, hA i j]

lemma Sym.square_zero {A : Mat ℝ} (hA : Sym A) (e : A*A = 0) : A = 0 := by
  ext i j
  have h : (A * A) i i = 0 := by rw [e]; rfl
  rw [Matrix.mul_apply] at h
  have hsum : ∑ k, (A i k)^2 = 0 := by
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro k _
    rw [hA k i, sq]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (A i k))).mp
    hsum j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hz

lemma Proj.trace_nonneg {M : Mat ℝ} (hM : Proj M) : 0 ≤ tr M := by
  have e (i : Ix) : 0 ≤ M i i := by
    conv_rhs => rw [← hM.2]
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => by rw [hM.1 k i, ← sq]; exact sq_nonneg _)
  exact add_nonneg (add_nonneg (e 0) (e 1)) (e 2)

lemma scalar_square_of_quartic {A : Mat ℝ} (hA : Sym A) (c : ℝ) (hc : c ≠ 0)
    (e : Q A = L (C c * Q A^2)) :
    A*A = ((1-4*c*tr A)/(8*c)) • A := by
  rw [L_scale, L_sq, LQ A hA, GQ A A hA hA] at e
  apply Q_inj hA.square (hA.scale _)
  rw [Q_scale]
  have hm : 8*c ≠ 0 := mul_ne_zero (by norm_num) hc
  have hn : C (8*c) ≠ (0 : Poly) := by
    rw [← map_zero (C : ℝ →+* Poly)]
    exact (C_injective Ix ℝ).ne hm
  apply mul_left_cancel₀ hn
  rw [← mul_assoc (C (8*c)) (C _), ← map_mul, mul_div_cancel₀ _ hm]
  simp only [map_sub, map_one, map_ofNat, map_mul] at e ⊢
  linear_combination -e

theorem scaled_projection {q : Poly} (hq : q.IsHomogeneous 2) (hne : q ≠ 0)
    (c : ℝ) (e : q = L (C c * q^2)) :
    ∃ (M : Mat ℝ) (t : ℝ), Proj M ∧ M ≠ 0 ∧ q = C t * Q M := by
  have hc : c ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, L_zero] at e
    exact hne e
  let A := Hess q
  have hA : Sym A := Hess_sym q
  have ha : Q A = q := Q_Hess hq
  have hn : A ≠ 0 := by
    intro h
    apply hne
    rw [← ha, h]
    simp [Q, lin]
  let t := (1 - 4*c*tr A) / (8*c)
  have sqA : A*A = t • A := scalar_square_of_quartic hA c hc (by rw [ha]; exact e)
  have ht : t ≠ 0 := by
    intro h
    rw [h, zero_smul] at sqA
    exact hn (hA.square_zero sqA)
  let M := t⁻¹ • A
  have he : t • M = A := by unfold M; rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
  have hm : M ≠ 0 := by
    intro h
    rw [h, smul_zero] at he
    exact hn he.symm
  refine ⟨M,t,⟨hA.scale _,?_⟩,hm,?_⟩
  · unfold M
    rw [Matrix.smul_mul, Matrix.mul_smul, sqA, inv_smul_smul₀ ht]
  · rw [← Q_scale, he, ha]

end Heat.Normal
