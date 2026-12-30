module

public import Heat.Mixed.Cube

@[expose] public section

/-! Coefficients in three variables and the six possible quadratic traces. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

def idx (i j k : ℕ) : Ix →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

def coeff3 (p : Poly) (i j k : ℕ) : ℝ := p.coeff (idx i j k)

@[simp] lemma idx0 (i j k : ℕ) : idx i j k 0 = i := by simp [idx]
@[simp] lemma idx1 (i j k : ℕ) : idx i j k 1 = j := by simp [idx]
@[simp] lemma idx2 (i j k : ℕ) : idx i j k 2 = k := by simp [idx]

lemma idx_eta (d : Ix →₀ ℕ) : idx (d 0) (d 1) (d 2) = d := by
  ext i; fin_cases i <;> simp

@[simp] lemma idx_eq (i j k a b c : ℕ) :
    idx i j k = idx a b c ↔ i = a ∧ j = b ∧ k = c := by
  constructor
  · intro h
    exact ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1,
      by simpa using DFunLike.congr_fun h 2⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

lemma monomial_idx (i j k : ℕ) (a : ℝ) :
    monomial (idx i j k) a = C a * (x^i*y^j*z^k) := by
  rw [← mul_assoc,← mul_assoc,x,y,z,C_mul_X_pow_eq_monomial,X_pow_eq_monomial,
    X_pow_eq_monomial,monomial_mul_monomial,monomial_mul_monomial,mul_one,mul_one]
  rfl

lemma D_monomial (a b c : ℝ) : D a b c = monomial (idx 2 0 0) a +
    monomial (idx 0 2 0) b + monomial (idx 0 0 2) c := by
  simp [monomial_idx,D]

lemma D_sq_monomial (a b c : ℝ) : D a b c^2 =
    monomial (idx 4 0 0) (a^2) + monomial (idx 0 4 0) (b^2) + monomial (idx 0 0 4) (c^2) +
    monomial (idx 2 2 0) (2*a*b) + monomial (idx 2 0 2) (2*a*c) +
    monomial (idx 0 2 2) (2*b*c) := by
  simp only [monomial_idx,D,map_pow,map_mul,map_ofNat]
  ring

lemma coeffPlus (p q : Poly) (m : Ix →₀ ℕ) : (p+q).coeff m = p.coeff m + q.coeff m := rfl
lemma coeffMinus (p q : Poly) (m : Ix →₀ ℕ) : (p-q).coeff m = p.coeff m - q.coeff m := rfl

lemma coeff_XD (p : Poly) (m : Ix →₀ ℕ) (i : Ix) :
    (X i * pderiv i p).coeff m = m i * p.coeff m := by
  rw [coeff_X_mul']
  by_cases h : m i = 0
  · simp [Finsupp.mem_support_iff,h]
  have h1 : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h)
  rw [ite_eq_left (Finsupp.mem_support_iff.mpr h),coeff_pderiv,tsub_add_cancel_of_le h1,Finsupp.tsub_apply,
    Finsupp.single_eq_same,← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.sub_add_cancel
      (Nat.pos_of_ne_zero h),mul_comm]

lemma coeff_G_D (p : Poly) (i j k : ℕ) (a b c : ℝ) :
    (G (D a b c) p).coeff (idx i j k) = 2*(i*a + j*b + k*c)*coeff3 p i j k := by
  have e : G (D a b c) p = C (2*a)*(X 0*pderiv 0 p) + C (2*b)*(X 1*pderiv 1 p) +
      C (2*c)*(X 2*pderiv 2 p) := by
    norm_num [D,G,x,y,z,pderiv_pow,map_ofNat]
    ring
  rw [e,coeffPlus,coeffPlus,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_XD,coeff_XD,coeff_XD,idx0,idx1,idx2,coeff3]
  ring

lemma coeff_L (p : Poly) (i j k : ℕ) :
    (L p).coeff (idx i j k) =
      (i+1:ℝ)*(i+2)*coeff3 p (i+2) j k +
      (j+1:ℝ)*(j+2)*coeff3 p i (j+2) k + (k+1:ℝ)*(k+2)*coeff3 p i j (k+2) := by
  have e0 : idx i j k + Finsupp.single 0 1 = idx (i+1) j k := by
    ext t; fin_cases t <;> simp
  have e1 : idx i j k + Finsupp.single 1 1 = idx i (j+1) k := by
    ext t; fin_cases t <;> simp
  have e2 : idx i j k + Finsupp.single 2 1 = idx i j (k+1) := by
    ext t; fin_cases t <;> simp
  have e (a b c : ℕ) (t : Ix) : idx a b c + Finsupp.single t 1 =
      idx (a + if t = 0 then 1 else 0) (b + if t = 1 then 1 else 0)
        (c + if t = 2 then 1 else 0) := by
    ext r; fin_cases t <;> fin_cases r <;> simp
  simp only [L,coeffPlus,coeff_pderiv,e0,e1,e2,idx0,idx1,idx2,coeff3]
  simp [e]
  ring

end Heat.Normal
