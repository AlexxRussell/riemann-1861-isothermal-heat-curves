module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

/-! Uniform analytic dependence of the heat kernel away from its
source. With the heat lag s²/4 the inverse squared length is 1/s².
At s = 0 the weighted exponential extends by zero. -/

def rate (s : ℝ) := (s^2)⁻¹

def weight (s r : ℝ) := rate s * exp (-(r*rate s))

def coeff (n : ℕ) (s r : ℝ) := weight s r * (rate s)^n / n.factorial

lemma rate_nn (s : ℝ) : 0 ≤ rate s := by unfold rate; positivity

lemma coeff_nn (n : ℕ) (s r : ℝ) : 0 ≤ coeff n s r := by
  have := rate_nn s
  unfold coeff weight
  positivity

lemma coeff_le (n : ℕ) (s : ℝ) {r d : ℝ} (hd : 0 < d) (hr : 2*d ≤ r) :
    coeff n s r * d^n ≤ d⁻¹ := by
  let t := rate s
  have ht : 0 ≤ t := rate_nn _
  have h₁ : d*t ≤ exp (d*t) := by linarith [add_one_le_exp (d*t)]
  have h₂ := Real.pow_div_factorial_le_exp (d*t) (by positivity) n
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le
  rw [← exp_add] at h₃
  rw [← one_div,le_div_iff₀ hd]
  calc
    _ = (d*t*((d*t)^n/n.factorial)) * exp (-(r*t)) := by
      unfold coeff weight t
      rw [mul_pow]
      ring
    _ ≤ exp (d*t+d*t) * exp (-(r*t)) := mul_le_mul_of_nonneg_right h₃ (exp_pos _).le
    _ ≤ 1 := by rw [← exp_add,exp_le_one_iff]; nlinarith

lemma coeff_vanish (n : ℕ) (s : ℝ) {r d : ℝ} (hd : 0 < d) (hr : 2*d ≤ r) :
    coeff n s r ≤ (↑(n+1) * d⁻¹ / d^(n+1)) * s^2 := by
  by_cases hs : s = 0
  · subst s
    simp [coeff,weight,rate]
  have h := (le_div_iff₀ (by positivity : 0 < d^(n+1))).mpr (coeff_le (n+1) s hd hr)
  calc
    _ = ↑(n+1) * coeff (n+1) s r * s^2 := by
      simp only [coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      unfold rate
      field_simp
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (sq_nonneg _)


variable {K : Type*} [TopologicalSpace K] {T R : C(K,ℝ)} {d : ℝ}

lemma coeff_cont (n : ℕ) (T : C(K,ℝ)) (hd : 0 < d) (hR : ∀ x, 2*d ≤ R x) :
    Continuous (fun x => coeff n (T x) (R x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases he : T x = 0
  · change Tendsto (fun z => coeff n (T z) (R z)) (𝓝 x) (𝓝 (coeff n (T x) (R x)))
    have hz : coeff n (T x) (R x) = 0 := by simp [he,coeff,weight,rate]
    rw [hz]
    have hu : Tendsto (fun z => (↑(n+1) * d⁻¹ / d^(n+1)) * (T z)^2) (𝓝 x) (𝓝 0) := by
      simpa only [he,zero_pow (by decide : 2 ≠ 0),mul_zero] using
        ((T.continuous.continuousAt (x := x)).tendsto.pow 2).const_mul
          (↑(n+1) * d⁻¹ / d^(n+1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => coeff_nn ..)
      (Eventually.of_forall fun z => coeff_vanish n (T z) hd (hR z))
  have ht : ContinuousAt (fun z => rate (T z)) x :=
    (T.continuous.continuousAt.pow 2).inv₀ (pow_ne_zero _ he)
  unfold coeff weight
  exact ((ht.mul (Real.continuous_exp.continuousAt.comp (R.continuous.continuousAt.mul ht).neg)).mul (ht.pow n)).div_const _

def term (T : C(K,ℝ)) (hd : 0 < d) (hR : ∀ x, 2*d ≤ R x) (n : ℕ) : C(K,ℝ) :=
  ⟨_,coeff_cont n T hd hR⟩

lemma coeff_sum (s r h : ℝ) : HasSum (fun n => coeff n s r * h^n) (weight s (r-h)) := by
  have he : HasSum (fun n : ℕ => (rate s * h)^n / n.factorial) (exp (rate s * h)) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable _).hasSum
  have heq : weight s (r-h) = weight s r * exp (rate s*h) := by
    rw [weight,weight,mul_assoc,← exp_add]
    ring_nf
  rw [heq]
  convert (he.mul_left (weight s r)) using 1
  funext n
  rw [mul_pow,coeff]
  ring

end Thermal
end Heat.Flows
