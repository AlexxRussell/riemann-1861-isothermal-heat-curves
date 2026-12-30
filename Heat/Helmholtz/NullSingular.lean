module

public import Heat.Helmholtz.NullSkew

@[expose] public section

/-! The singular branch of the vertical Riccati system. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix

variable {R : Type*} [Field R] [CharZero R]


def hess (p q r : R) : Mat R := !![p,q;q,r]
def rates (μ ν : R) : Mat R := !![μ,0;0,ν]

def target (μ ν ρ p q r : R) :=
  hess ((ρ-2*μ)*p/2) ((ρ-μ-ν)*q/2) ((ρ-2*ν)*r/2)

def defect (μ ν ρ p q r : R) :=
  rates μ ν * hess p q r - target μ ν ρ p q r

variable {p q r μ ν ρ : R} {K L : Mat R}

omit [Field R] [CharZero R] in
lemma hess_symm (p q r : R) : (hess p q r)ᵀ = hess p q r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hess]

omit [CharZero R] in
lemma rates_symm (μ ν : R) : (rates μ ν)ᵀ = rates μ ν := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rates]

omit [CharZero R] in
lemma det_hess (p q r : R) : (hess p q r).det = p*r - q^2 := by
  simp [hess,det_fin_two,pow_two]

lemma defect_ne (hm : μ ≠ ν) (hh : (hess p q r).det ≠ 0) :
    defect μ ν ρ p q r ≠ 0 := by
  intro h
  have h₀ := entry h 0 0
  have h₁ := entry h 0 1
  have h₂ := entry h 1 0
  have h₃ := entry h 1 1
  simp [defect,target,hess,rates] at h₀ h₁ h₂ h₃
  have hq : q = 0 := (mul_eq_zero.mp (show (μ-ν)*q = 0 by linear_combination h₁ - h₂)).resolve_left (sub_ne_zero.mpr hm)
  rw [det_hess,hq] at hh
  simp only [ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero] at hh
  apply hm
  have hd : (μ-ν)*(p*r) = 0 := by linear_combination r/2*h₀ - p/2*h₃
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hh)

lemma det_target_ne (hm : μ ≠ ν) (ha : μ ≠ ρ) (hb : ν ≠ ρ) (hh : (hess p q r).det ≠ 0)
    (hz : defect μ ν ρ p q r * rates μ ν = 0) : (target μ ν ρ p q r).det ≠ 0 := by
  have h₀ := entry hz 0 0
  have h₁ := entry hz 0 1
  have h₂ := entry hz 1 0
  have h₃ := entry hz 1 1
  simp [defect,target,hess,rates,Matrix.mul_apply,Fin.sum_univ_two,-mul_eq_zero] at h₀ h₁ h₂ h₃
  have u₀ : μ * ((4*μ-ρ)*p) = 0 := by linear_combination 2*h₀
  have u₁ : ν * ((3*μ+ν-ρ)*q) = 0 := by linear_combination 2*h₁
  have u₂ : μ * ((μ+3*ν-ρ)*q) = 0 := by linear_combination 2*h₂
  have u₃ : ν * ((4*ν-ρ)*r) = 0 := by linear_combination 2*h₃
  have hq : q = 0 := by
    by_contra hne
    by_cases hμ : μ = 0
    · have hν : ν ≠ 0 := fun hν => hm (hμ.trans hν.symm)
      have hv := (mul_eq_zero.mp ((mul_eq_zero.mp u₁).resolve_left hν)).resolve_right hne
      exact hb (by linear_combination hv-3*hμ)
    have hv := (mul_eq_zero.mp ((mul_eq_zero.mp u₂).resolve_left hμ)).resolve_right hne
    by_cases hν : ν = 0
    · exact ha (by linear_combination hv-3*hν)
    have hw := (mul_eq_zero.mp ((mul_eq_zero.mp u₁).resolve_left hν)).resolve_right hne
    exact hm (by linear_combination (hw-hv)/2)
  rw [det_hess,hq] at hh
  simp only [ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero] at hh
  have hp : p ≠ 0 := left_ne_zero_of_mul hh
  have hr : r ≠ 0 := right_ne_zero_of_mul hh
  have hμ' : ρ-2*μ ≠ 0 := by
    intro he
    by_cases hμ : μ = 0
    · exact ha (by linear_combination -hμ-he)
    have h := (mul_eq_zero.mp ((mul_eq_zero.mp u₀).resolve_left hμ)).resolve_right hp
    exact ha (by linear_combination -(h+3*he)/2)
  have hν' : ρ-2*ν ≠ 0 := by
    intro he
    by_cases hν : ν = 0
    · exact hb (by linear_combination -hν-he)
    have h := (mul_eq_zero.mp ((mul_eq_zero.mp u₃).resolve_left hν)).resolve_right hr
    exact hb (by linear_combination -(h+3*he)/2)
  rw [target,det_hess,hq]
  simp only [ne_eq,mul_zero,zero_div,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hμ' hp) (by norm_num)) (div_ne_zero (mul_ne_zero hν' hr) (by norm_num))

end Heat.Helmholtz.Null
