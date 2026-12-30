module

public import Heat.Flows.HeatSmooth
public import Heat.Flows.FactorialBounds
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Point → E} {x : Point}

lemma norm_powers (h : AnalyticAt ℝ F x) (n : ℕ) :
    ‖(traceLap^[n] F) x‖ ≤ 3^n * ‖iteratedFDeriv ℝ (2*n) F x‖ := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,pow_succ,Nat.mul_succ]
    apply (ih (ana_trace h)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_trace h (2*n)) (by positivity)

end

lemma double_factorial (n : ℕ) :
    ((2*n).factorial : ℝ) ≤ 4^n * (n.factorial : ℝ)^2 := by
  have he := Nat.choose_mul_factorial_mul_factorial (n := 2*n) (k := n) (by omega)
  rw [show 2*n-n=n by omega] at he
  have hh : (2*n).factorial ≤ 4^n * n.factorial^2 := by
    rw [← he,← show (2:ℕ)^2=4 by decide,← pow_mul,sq n.factorial,← mul_assoc]
    gcongr
    exact Nat.choose_le_two_pow _ _
  exact_mod_cast hh

lemma norm_powers_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Point → E} {x : Point} {C A : ℝ} (h : AnalyticAt ℝ F x)
    (hc : 0 < C) (ha : 0 < A)
    (hb : ∀ n : ℕ, ‖iteratedFDeriv ℝ n F x‖ ≤ C * A^n * n.factorial) (n : ℕ) :
    ‖(traceLap^[n] F) x‖ ≤ C * (12*A^2)^n * (n.factorial:ℝ)^2 := by
  apply (norm_powers h n).trans
  calc
    _ ≤ (3:ℝ)^n * (C * A^(2*n) * ((2*n).factorial:ℝ)) := by gcongr; exact hb _
    _ ≤ 3^n * (C * A^(2*n) * (4^n * (n.factorial:ℝ)^2)) := by gcongr; exact double_factorial _
    _ = _ := by
      rw [show (12:ℝ) = 3*4 by norm_num,mul_pow,mul_pow,pow_mul]
      ring

end Thermal
end Heat.Flows
