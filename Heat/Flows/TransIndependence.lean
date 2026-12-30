module

public import Heat.Flows.TransPulse

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


/-- Three successive second differences separate a genuine quadratic
from every exponential times an affine function, at any real rate. -/
lemma recurrence {A B C D F k : ℝ}
    (h : ∀ s : ℝ, A + B*s + C*s^2 = exp (k*s) * (D + F*s)) : C = 0 := by
  let P := fun s => A + B*s + C*s^2
  let z := exp k
  have hr (s : ℝ) : P (s+2) - 2*z*P (s+1) + z^2*P s = 0 := by
    simp only [P,z,h,mul_add,mul_one,mul_two,Real.exp_add]
    ring
  have hz : 2*C*(z-1)^2 = 0 := by
    unfold P at hr
    linear_combination hr 2 - 2 * hr 1 + hr 0
  rcases mul_eq_zero.mp hz with he|he
  · exact (mul_eq_zero.mp he).resolve_left two_ne_zero
  have he' := sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  have ht := hr 0
  rw [he'] at ht
  unfold P at ht
  linarith

lemma independence {A B C D F k : ℝ} (hi : IsOpen I) (ht : I.Nonempty)
    (h : ∀ s ∈ I, A + B*s + C*s^2 = exp (k*s) * (D + F*s)) : C = 0 := by
  have h₁ : AnalyticOnNhd ℝ (fun s : ℝ => A + B*s + C*s^2) univ := by
    intro y _
    apply ContDiffAt.analyticAt
    fun_prop
  have h₂ : AnalyticOnNhd ℝ (fun s : ℝ => exp (k*s) * (D + F*s)) univ := by
    intro y _
    apply ContDiffAt.analyticAt
    fun_prop
  obtain ⟨t,hu⟩ := ht
  have he := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ isPreconnected_univ (mem_univ t)
    ((hi.eventually_mem hu).mono h)
  exact recurrence (fun s => he (mem_univ s))

end Transnormal
end Heat.Flows
