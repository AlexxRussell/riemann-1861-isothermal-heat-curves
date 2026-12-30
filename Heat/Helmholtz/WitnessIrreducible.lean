module

public import Heat.Helmholtz.WitnessCompletion

@[expose] public section

/-! Every power completion of degree at least three gives a graph in no affine quadric. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

open Hol.Cube

lemma power_coefficients {n : ℕ} (hn : 3 ≤ n) {d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ : ℝ}
    (h : ∀ x y, quadratic d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ x y (x^n + x*y) = 0) :
    d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 ∧ d₄ = 0 ∧
    d₅ = 0 ∧ d₆ = 0 ∧ d₇ = 0 ∧ d₈ = 0 ∧ d₉ = 0 := by
  unfold quadratic at h
  have sq (u : ℝ) : d₇ + d₈*u + d₉*u^2 = 0 := by
    linear_combination (h u 1 + h u (-1))/2 - h u 0
  have e₇ : d₇ = 0 := by simpa using sq 0
  have e₈ : d₈ = 0 := by linarith only [sq 1,sq (-1)]
  have e₉ : d₉ = 0 := by linarith only [sq 1,sq (-1),e₇]
  subst d₇ d₈ d₉
  have lin (u : ℝ) : d₂ + (d₃+d₅)*u + d₆*u^2 = 0 := by
    linear_combination (h u 1 - h u (-1))/2
  have e₂ : d₂ = 0 := by simpa using lin 0
  have e₆ : d₆ = 0 := by linarith only [lin 1,lin (-1),e₂]
  have e₅ : d₃ + d₅ = 0 := by linarith only [lin 1,lin (-1)]
  subst d₂ d₆
  have e₀ : d₀ = 0 := by simpa [zero_pow (show n ≠ 0 by omega)] using h 0 0
  subst d₀
  have z (u : ℝ) : d₁*u + d₃*u^n + d₄*u^2 = 0 := by simpa using h u 0
  have z₁ := z 1
  have z₄ := z 4
  rw [one_pow] at z₁
  rw [show (4 : ℝ) ^ n = (2^n : ℝ) ^ 2 by
    rw [← pow_mul,Nat.mul_comm,pow_mul];norm_num] at z₄
  have ht : 4 < (2:ℝ)^n := by
    exact lt_of_le_of_lt (by norm_num : (4:ℝ) ≤ 2^2)
      (pow_lt_pow_right₀ (by norm_num) (show 2 < n by omega))
  have e₃ : d₃ = 0 := by
    apply (mul_eq_zero.mp (show d₃*((2^n-2)*(2^n-4)) = 0 by
      linear_combination z₄ - 6 * z 2 + 8 * z₁)).resolve_right
    exact mul_ne_zero (by linarith) (by linarith)
  have e₁ : d₁ = 0 := by linarith only [z₁,z 2,congrArg (· * 2^n) e₃,e₃]
  refine ⟨rfl,e₁,rfl,e₃,?_,?_,rfl,rfl,rfl,rfl⟩ <;> linarith only [e₁,e₃,e₅,z₁]

theorem power_graph {n : ℕ} (hn : 3 ≤ n) (ho : IsOpen U) (hp : p ∈ U)
    (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p) (hr : regular a b p) :
    NoQuadric U a b (fun x => a x ^ n + a x * b x) := by
  intro d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ hz
  apply power_coefficients hn
  exact identity ho hp ha hb hr
    (F:=fun u v => quadratic d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ u v (u^n + u*v))
    (by intro x; unfold quadratic; apply ContDiffAt.analyticAt; fun_prop) hz

end Heat.Helmholtz.Witness
