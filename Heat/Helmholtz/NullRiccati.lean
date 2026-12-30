module

public import Heat.Helmholtz.NullSingular

@[expose] public section

/-! Distinct real diagonal rates force a constant diagonal Riccati matrix. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix

variable {R : Type*} [Field R] [CharZero R]


omit [CharZero R] in
lemma skew_of_deriv {K H A C : Mat R} (hh : Hᵀ = H) (hc : Cᵀ = C)
    (he : K*H*Kᵀ = C) (hv : (A-K*K)*H*Kᵀ + K*H*(A-K*K)ᵀ = 0) :
    Skew ((A*H-C)*Kᵀ) := by
  unfold Skew
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_sub,Matrix.transpose_mul,hh,hc]
  rw [Matrix.transpose_sub,Matrix.transpose_mul] at hv
  rw [← he]
  simp only [sub_mul,mul_sub,Matrix.mul_assoc] at hv ⊢
  rw [← hv]
  abel

omit [CharZero R] in
lemma left_must_vanish {M K : Mat R} (hk : K.det ≠ 0) (hz : M*Kᵀ = 0) : M = 0 := by
  apply Matrix.transpose_injective
  apply left_cancel hk
  simpa [Matrix.transpose_mul] using congrArg transpose hz

omit [CharZero R] in
lemma det_factor {K H C : Mat R} (he : K*H*Kᵀ = C) (hc : C.det ≠ 0) : K.det ≠ 0 := by
  intro hz
  apply hc
  rw [← he]
  simp [det_mul,hz]

variable {p q r μ ν ρ : R} {K : Mat R}
local notation "D₀" => defect μ ν ρ p q r
local notation "Λ" => rates μ ν
local notation "C₀" => target μ ν ρ p q r
local notation "H₀" => hess p q r

lemma det_defect_ne (hm : μ ≠ ν) (ha : μ ≠ ρ) (hb : ν ≠ ρ) (hh : det H₀ ≠ 0)
    (he : K*H₀*Kᵀ = C₀) (hs : Skew (D₀*Kᵀ)) (ht : Skew (D₀*(Λ-K*K)ᵀ)) : det D₀ ≠ 0 := by
  intro hz
  have hs' := hs.singular (by rw [det_mul,hz,zero_mul])
  have ht' := ht.singular (by rw [det_mul,hz,zero_mul])
  rw [Matrix.transpose_sub,Matrix.transpose_mul,rates_symm,mul_sub,← Matrix.mul_assoc,hs',
    Matrix.zero_mul,sub_zero] at ht'
  have hk := det_factor he (det_target_ne hm ha hb hh ht')
  exact defect_ne hm hh (left_must_vanish hk hs')

lemma skew_product_ne (hm : μ ≠ ν) (ha : μ ≠ ρ) (hb : ν ≠ ρ) (hh : det H₀ ≠ 0)
    (he : K*H₀*Kᵀ = C₀) (hs : Skew (D₀*Kᵀ)) (ht : Skew (D₀*(Λ-K*K)ᵀ)) : D₀*Kᵀ ≠ 0 := by
  intro hz
  have hd := det_defect_ne hm ha hb hh he hs ht
  have hk : Kᵀ = 0 := left_cancel hd (hz.trans (Matrix.mul_zero _).symm)
  have hk' : K = 0 := by simpa using congrArg transpose hk
  rw [hk',Matrix.zero_mul,Matrix.zero_mul] at he
  rw [hk',Matrix.zero_mul,sub_zero,rates_symm] at ht
  have ha' : D₀*Λ = 0 := by
    apply ht.symmetric
    rw [defect,← he,sub_zero,Matrix.transpose_mul,Matrix.transpose_mul,hess_symm,rates_symm,
      Matrix.mul_assoc]
  exact det_target_ne hm ha hb hh ha' (by rw [← he,det_zero])

lemma square_eq (hm : μ ≠ ν) (ha : μ ≠ ρ) (hb : ν ≠ ρ) (hh : det H₀ ≠ 0)
    (he : K*H₀*Kᵀ = C₀)
    (hv : (Λ-K*K)*H₀*Kᵀ + K*H₀*(Λ-K*K)ᵀ = 0)
    (ht : Skew (D₀*(Λ-K*K)ᵀ)) : K*K = Λ := by
  have hs : Skew (D₀*Kᵀ) := skew_of_deriv (hess_symm ..) (hess_symm ..) he hv
  have hd := det_defect_ne hm ha hb hh he hs ht
  have hn := skew_product_ne hm ha hb hh he hs ht
  have hk : K.det ≠ 0 := by
    intro h
    exact hn (hs.singular (by simp [det_mul,h]))
  have hc : C₀ ≠ 0 := by
    intro h
    have h₀ := congrArg det (he.trans h)
    simp [det_mul,hk,hh] at h₀
  exact (sub_eq_zero.mp (zero_derivative hd hs ht hn he hc hv)).symm

omit [CharZero R] in
lemma diagonal (hm : μ ≠ ν) (hk : K*K = Λ) :
    K = rates (K 0 0) (K 1 1) ∧ (K 0 0)^2 = μ ∧ (K 1 1)^2 = ν := by
  have h : K*Λ = Λ*K := by rw [← hk,Matrix.mul_assoc]
  have h₁ := entry h 0 1
  have h₂ := entry h 1 0
  have h₃ := entry hk 0 0
  have h₄ := entry hk 1 1
  simp [rates,Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂ h₃ h₄
  have h01 : K 0 1 = 0 := (mul_eq_zero.mp (show (μ-ν)*K 0 1 = 0 by linear_combination -h₁)).resolve_left (sub_ne_zero.mpr hm)
  have h10 : K 1 0 = 0 := (mul_eq_zero.mp (show (μ-ν)*K 1 0 = 0 by linear_combination h₂)).resolve_left (sub_ne_zero.mpr hm)
  refine ⟨?_,by simpa [h01,pow_two] using h₃,by simpa [h10,pow_two] using h₄⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rates,h01,h10]

end Heat.Helmholtz.Null
