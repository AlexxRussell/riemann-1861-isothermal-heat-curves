module

public import Heat.Helmholtz.NullForce
public import Heat.Helmholtz.NullRiccati

@[expose] public section

/-! Matrix calculus for the vertical system. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {u v s t p q r : Frac o} {μ ν ρ : ℝ}

def generator (u v s t : Frac o) : Mat (Frac o) := !![u,s;v,t]
def δ (A : Mat (Frac o)) : Mat (Frac o) := Matrix.of fun i j => Z (A i j)

lemma δ_mul (A B : Mat (Frac o)) : δ (A*B) = δ A*B + A*δ B := by
  ext i j
  simp only [δ,Matrix.of_apply,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_two,Z_add,Z_mul]
  ring

lemma δ_transpose (A : Mat (Frac o)) : δ Aᵀ = (δ A)ᵀ := rfl

lemma δ_add (A B : Mat (Frac o)) : δ (A+B) = δ A + δ B := by
  ext i j
  exact Z_add _ _

lemma δ_sub (A B : Mat (Frac o)) : δ (A-B) = δ A - δ B := by
  ext i j
  exact Z_sub _ _

lemma δ_zero : δ (0 : Mat (Frac o)) = 0 := by
  ext i j
  exact Z_zero

lemma δ_skew {A : Mat (Frac o)} (h : Skew A) : Skew (δ A) := by
  unfold Skew at h ⊢
  rw [← δ_transpose,← δ_add,h,δ_zero]

lemma Z_half (p : Frac o) : Z (p/2) = Z p/2 := by
  have hn : (2:Frac o) ≠ 0 := by norm_num
  have h := congrArg Z (div_mul_cancel₀ p hn)
  rw [Z_mul,Z_two,mul_zero,add_zero] at h
  exact (eq_div_iff hn).mpr h

lemma δ_hess (hp : Z p = 0) (hq : Z q = 0) (hr : Z r = 0) :
    δ (hess p q r) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [δ,hess,hp,hq,hr]

lemma δ_rates (μ ν : ℝ) : δ (rates (C o μ) (C o ν)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [δ,rates]

lemma δ_target (μ ν ρ : ℝ) (hp : Z p = 0) (hq : Z q = 0) (hr : Z r = 0) :
    δ (target (C o μ) (C o ν) (C o ρ) p q r) = 0 := by
  unfold target
  apply δ_hess <;> simp [Z_half,hp,hq,hr]

lemma δ_defect (μ ν ρ : ℝ) (hp : Z p = 0) (hq : Z q = 0) (hr : Z r = 0) :
    δ (defect (C o μ) (C o ν) (C o ρ) p q r) = 0 := by
  rw [defect,δ_sub,δ_mul,δ_hess hp hq hr,δ_rates,δ_target μ ν ρ hp hq hr]
  simp

lemma Riccati.matrix (h : Riccati u v s t μ ν) :
    δ (generator u v s t) = rates (C o μ) (C o ν) - generator u v s t * generator u v s t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [δ,generator,rates]
  · linear_combination h.i
  · linear_combination h.k
  · linear_combination h.j
  linear_combination h.l

lemma Coeffs.matrix (h : Coeffs u v s t p q r μ ν ρ) :
    generator u v s t * hess p q r * (generator u v s t)ᵀ =
      target (C o μ) (C o ν) (C o ρ) p q r := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [hess,generator,target]
  · linear_combination -h.i/2
  · linear_combination -h.j/2
  · linear_combination -h.k/2
  linear_combination -h.l/2

end Heat.Helmholtz.Null
