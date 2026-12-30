module

public import Heat.Flows.KernelTerms

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

variable {k b c d e f a m n u v w : ℝ}

lemma three_samples {p q r : ℝ}
    (h : ∀ z : ℝ, z ≠ 0 → p + q*z = 0 ∨ r + q*z = 0) :
    q = 0 := by
  rcases h 1 (by norm_num) with h₁|h₁ <;>
    rcases h 2 (by norm_num) with h₂|h₂ <;>
    rcases h 3 (by norm_num) with h₃|h₃ <;> linarith

theorem System.no_c (h : System k b c d e f a m n u v w) (hk : k ≠ 0) (hk' : k ≠ 1) :
    c = 0 := by
  by_contra hc
  have hk₁ := sub_ne_zero.mpr hk'
  have h₁ := congrFun (h.leading 1 0 0) 2
  simp only [mul_one,mul_zero,add_zero,Pi.zero_apply,sweep_x] at h₁
  have hb : b = 0 := by simpa [mul_eq_zero,hc,hk,hk₁] using h₁
  subst b
  have h₀ (z : ℝ) (hz : z ≠ 0) : d+f*z = 0 ∨ -d*k+d+f*z = 0 := by
    have h₂ := congrFun (h.leading 0 1 z) 2
    simp only [mul_one,mul_zero,zero_add,off_y,Pi.zero_apply] at h₂
    simpa [mul_eq_zero,hc,hk,hk₁,hz] using h₂
  have hf := three_samples h₀
  subst f
  have hd : d = 0 := by
    rcases h₀ 1 (by norm_num) with hh|hh
    · simpa using hh
    · exact (mul_eq_zero.mp (show d*(k-1) = 0 by linarith)).resolve_right hk₁
  subst d
  have he (z : ℝ) : 2*c*k*z-e = 0 := by
    have h₂ := congrFun (h.leading 1 1 z) 1
    simp only [mul_one,zero_mul,add_zero,zero_add,last_c,Pi.zero_apply] at h₂
    simpa [mul_eq_zero,hc,hk,hk₁] using h₂
  exact mul_ne_zero hc hk (by linarith [he 0,he 1])

theorem System.no_kernel_mixing (h : System k b c d e f a m n u v w) (hk : k ≠ 0)
    (hk' : k ≠ 1) : c = 0 ∧ d = 0 := by
  have hc := h.no_c hk hk'
  subst c
  refine ⟨rfl,?_⟩
  by_contra hd
  have hk₁ := sub_ne_zero.mpr hk'
  have h₁ := congrFun (h.leading 0 1 0) 2
  simp only [mul_one,mul_zero,add_zero,zero_add,Pi.zero_apply,sweep_y] at h₁
  have hb : b = 0 := by simpa [mul_eq_zero,hd,hk,hk₁] using h₁
  subst b
  have hf : f = 0 := by
    have h₂ := congrFun (h.leading 1 0 1) 2
    have h₃ := off_x k d e f 1
    simp only [mul_one,mul_zero,add_zero,zero_add,Pi.zero_apply] at h₂ h₃
    rw [h₃] at h₂
    simpa [mul_eq_zero,hd,hk,hk₁] using h₂
  subst f
  have he (z : ℝ) : 2*d*z+e = 0 := by
    have h₂ := congrFun (h.leading 1 1 z) 1
    simp only [mul_one,zero_mul,add_zero,zero_add,last_d,Pi.zero_apply] at h₂
    simpa [mul_eq_zero,hd,hk,hk₁] using h₂
  exact hd (by linarith [he 0,he 1])

end Quadratic.Axis
end Heat.Flows
