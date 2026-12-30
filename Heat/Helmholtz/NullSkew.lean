module

public import Heat.Helmholtz.Partition
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! The skew subspace in dimension two is a line. Applying it to a
constant quadratic form removes the vertical Riccati derivative. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {R : Type*} [Field R] [CharZero R]

def Skew (M : Mat R) : Prop := M + Mᵀ = 0

def rot (t : R) : Mat R := !![0,t;-t,0]

omit [Field R] [CharZero R] in
lemma entry {A B : Mat R} (h : A = B) (i j : Fin 2) : A i j = B i j :=
  congrFun (congrFun h i) j

variable {M N D K H C L : Mat R}

lemma Skew.form (h : Skew M) : M = rot (M 0 1) := by
  unfold Skew at h
  have h₀ : M 0 0 + M 0 0 = 0 := entry h 0 0
  have h₁ : M 1 1 + M 1 1 = 0 := entry h 1 1
  have h₂ : M 1 0 + M 0 1 = 0 := entry h 1 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot] <;>
    first | linear_combination h₀/2 | linear_combination h₁/2 | linear_combination h₂

lemma Skew.singular (h : Skew M) (hz : M.det = 0) : M = 0 := by
  have he : M 0 1 = 0 := by
    rw [h.form] at hz
    simpa [det_fin_two,rot,← pow_two] using hz
  rw [h.form,he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

lemma Skew.ratio (h : Skew M) (h' : Skew N) (hn : M ≠ 0) :
    ∃ t : R, N = t • M := by
  have h₀ : M 0 1 ≠ 0 := by
    intro he
    apply hn
    rw [h.form,he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]
  refine ⟨N 0 1 / M 0 1,?_⟩
  conv => lhs; rw [h'.form]
  conv => rhs; rhs; rw [h.form]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot,mul_neg,div_mul_cancel₀ _ h₀]

lemma Skew.symmetric (h : Skew M) (hm : Mᵀ = M) : M = 0 := by
  unfold Skew at h
  rw [hm] at h
  ext i j
  have he := entry h i j
  simp only [Matrix.add_apply,Matrix.zero_apply] at he ⊢
  linear_combination he/2

omit [CharZero R] in
lemma left_cancel (hd : D.det ≠ 0) (h : D * M = D * N) : M = N := by
  have e := congrArg (D⁻¹ * ·) h
  rwa [D.nonsing_inv_mul_cancel_left _ (isUnit_iff_ne_zero.mpr hd),
    D.nonsing_inv_mul_cancel_left _ (isUnit_iff_ne_zero.mpr hd)] at e

lemma ratio_derivative (hd : D.det ≠ 0) (hs : Skew (D * Kᵀ)) (ht : Skew (D * Lᵀ))
    (hn : D * Kᵀ ≠ 0) : ∃ t : R, L = t • K := by
  obtain ⟨t,he⟩ := hs.ratio ht hn
  refine ⟨t,?_⟩
  apply Matrix.transpose_injective
  rw [Matrix.transpose_smul]
  apply left_cancel hd
  rwa [Matrix.mul_smul]

lemma zero_derivative (hd : D.det ≠ 0) (hs : Skew (D * Kᵀ)) (ht : Skew (D * Lᵀ))
    (hn : D * Kᵀ ≠ 0) (he : K*H*Kᵀ = C) (hc : C ≠ 0)
    (hv : L*H*Kᵀ + K*H*Lᵀ = 0) : L = 0 := by
  obtain ⟨t,rfl⟩ := ratio_derivative hd hs ht hn
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.transpose_smul,Matrix.mul_smul,he,← add_smul] at hv
  have h₀ : t+t = 0 := (smul_eq_zero.mp hv).resolve_right hc
  rw [show t = 0 by linear_combination h₀/2,zero_smul]

end Heat.Helmholtz.Null
