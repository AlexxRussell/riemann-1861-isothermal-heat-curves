module

public import Heat.Helmholtz.SharpPair
public import Heat.Helmholtz.Inhabited

@[expose] public section

/-! Sharpness at every positive third eigenvalue other than one.
All four independent modes give class-four triples on x>0. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


namespace Sharp

open Flows.Parallel

lemma belongs {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (h₁ : 1 ≠ k^2) :
    Belongs half product exponential (mode c k) .two := by
  have hb : regular exponential (mode c k) base := by
    intro he
    have h := congrFun he 0
    rw [de.grad,(dmode c k).grad,cross_apply] at h
    simp [base,exponential,hc] at h
  have ha : regular (mode c k) product base := by
    intro he
    have h := congrFun he 0
    rw [(dmode c k).grad,dprod.grad,cross_apply] at h
    simp [base,mode,product,hk] at h
  obtain ⟨hv,hi⟩ := independent_at open_half base_mem (regular_pair base_mem) hb ha
  exact ⟨hv,hi,(active_rank (completion hk h₁ c) open_half connected_half hi.1).symm.trans rank⟩

lemma exp_pair {k : ℝ} (hk : k ≠ 0) {a b : ℝ}
    (he : ∀ z : ℝ, a*exp (k*z) + b*exp (-k*z) = 0) : a = 0 ∧ b = 0 := by
  have h₀ : a+b = 0 := by simpa using he 0
  have h₁ : a*exp k+b*exp (-k) = 0 := by simpa using he 1
  have ht : exp k - exp (-k) ≠ 0 := sub_ne_zero.mpr (exp_injective.ne (fun he => hk (by linarith)))
  have ha : a = 0 := by
    apply mul_right_cancel₀ ht
    linear_combination h₁ - exp (-k)*h₀
  exact ⟨ha,by simpa [ha] using h₀⟩

def four (k : ℝ) : Fin 4 → Scalar := ![mode 1 k,mode 1 (-k),mode 2 k,mode 2 (-k)]

lemma independent {k : ℝ} (hk : k ≠ 0) (r : Fin 4 → ℝ)
    (hr : ∀ x ∈ half, ∑ i, r i*four k i x = 0) : ∀ i, r i = 0 := by
  have he (y z : ℝ) := hr ![1,y,z] (show 0 < (1:ℝ) from zero_lt_one)
  have h₁ : ∀ z : ℝ, r 0*exp (k*z) + r 1*exp (-k*z) = 0 := by
    intro z
    have h := he (-(1/2)) z
    simp [Fin.sum_univ_four,four,mode,product] at h
    rw [neg_mul]
    linear_combination 2*h
  have h₂ : ∀ z : ℝ, r 2*exp (k*z) + r 3*exp (-k*z) = 0 := by
    intro z
    have h := he (-1) z
    simp [Fin.sum_univ_four,four,mode,product] at h
    rw [neg_mul]
    linear_combination -h
  obtain ⟨a,b⟩ := exp_pair hk h₁
  obtain ⟨c,d⟩ := exp_pair hk h₂
  intro i
  fin_cases i <;> assumption

theorem sharp {k : ℝ} (hk : k ≠ 0) (h₁ : 1 ≠ k^2) :
    pairRank half product exponential = 2 ∧
    (∀ i, Triple half product exponential (four k i) 0 1 (k^2) ∧
      Belongs half product exponential (four k i) .two) ∧
    ∀ r : Fin 4 → ℝ, (∀ x ∈ half, ∑ i, r i*four k i x = 0) → ∀ i, r i = 0 := by
  refine ⟨rank,?_,independent hk⟩
  have hk' := neg_ne_zero.mpr hk
  have h₁' : 1 ≠ (-k)^2 := by simpa using h₁
  intro i
  fin_cases i
  · exact ⟨completion hk h₁ 1,belongs one_ne_zero hk h₁⟩
  · exact ⟨by have hh := completion hk' h₁' 1; rw [neg_sq] at hh; exact hh,belongs one_ne_zero hk' h₁'⟩
  · exact ⟨completion hk h₁ 2,belongs two_ne_zero hk h₁⟩
  exact ⟨by have hh := completion hk' h₁' 2; rw [neg_sq] at hh; exact hh,belongs two_ne_zero hk' h₁'⟩

end Sharp

end Heat.Helmholtz.Fiber
