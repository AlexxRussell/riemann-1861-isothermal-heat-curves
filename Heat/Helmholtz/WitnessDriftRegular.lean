module

public import Heat.Helmholtz.WitnessDriftClass

@[expose] public section

/-! The only exceptional vertical lines have common sine zeros or common cosine zeros. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Drift

lemma tangent₀ (p : Point) : tangent A B p 0 =
    -(E p * T p) * (cos (p 0) * sin (p 0)) * (1 + sin (p 1)^2) := by
  rw [tangent,dA.grad,dB.grad,cross_apply]
  simp only [Matrix.cons_val,A,B]
  linear_combination -(E p * T p * cos (p 0) * sin (p 0))*sin_sq_add_cos_sq (p 1)

lemma tangent₂ (p : Point) : tangent A B p 2 =
    E p * T p * (sin (p 1)^2 - sin (p 0)^2) := by
  rw [tangent,dA.grad,dB.grad,cross_apply]
  simp only [Matrix.cons_val]
  linear_combination E p * T p * sin (p 1)^2 * sin_sq_add_cos_sq (p 0) -
    E p * T p * sin (p 0)^2 * sin_sq_add_cos_sq (p 1)

lemma regular_iff (p : Point) :
    regular A B p ↔ (sin (p 0) ≠ 0 ∨ sin (p 1) ≠ 0) ∧ (cos (p 0) ≠ 0 ∨ cos (p 1) ≠ 0) := by
  constructor
  · intro h
    constructor
    · by_contra! hz
      apply h
      rw [dA.grad,dB.grad,cross_apply]
      funext i
      fin_cases i <;> simp [A,B,hz.1,hz.2]
    by_contra! hz
    apply h
    rw [dA.grad,dB.grad,cross_apply]
    funext i
    fin_cases i <;> simp [A,B,hz.1,hz.2]
  rintro ⟨hs,hc⟩ h
  have h₀ := tangent₀ p
  have h₂ := tangent₂ p
  rw [tangent,h,Pi.zero_apply,eq_comm] at h₀ h₂
  have hE : E p * T p ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 (Real.exp_ne_zero _))
  have h₁ : (1 + sin (p 1)^2) ≠ 0 := by positivity
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hE)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right h₁)).resolve_left
    (neg_ne_zero.mpr hE)) with hx|hx
  · have hy : cos (p 1) = 0 := by
      nlinarith [sin_sq_add_cos_sq (p 0), sin_sq_add_cos_sq (p 1)]
    exact (hc.resolve_left (not_ne_iff.mpr hx)) hy
  have hy : sin (p 1) = 0 := by nlinarith
  exact (hs.resolve_left (not_ne_iff.mpr hx)) hy

end Drift

end Heat.Helmholtz.Witness
