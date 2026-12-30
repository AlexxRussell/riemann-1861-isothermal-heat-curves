module

public import Heat.Flows.HeatKernel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

open MeasureTheory

lemma density_integrable : Integrable density := by
  have h : Integrable (fun x : ℝ => exp (-(1:ℝ)*x^2)) := integrable_exp_neg_mul_sq zero_lt_one
  have he : density = fun z : Point => ∏ i, exp (-(1:ℝ)*(z i)^2) := by
    funext z
    simp [density,squareDist,← Finset.sum_neg_distrib,Real.exp_sum]
  rw [he]
  exact Integrable.fintype_prod (μ := fun _ : Fin 3 => volume)
    (f := fun _ (x : ℝ) => exp (-(1:ℝ)*x^2)) (fun _ => h)

lemma density_cont : Continuous density :=
  Real.continuous_exp.comp (dist_smooth 0).continuous.neg

def mass := ∫ x, density x

lemma mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_ne_zero density_cont density_integrable
    (fun _ => (exp_pos _).le) (exp_pos (-squareDist 0 (0:Point))).ne'

lemma change_variables (x : Point) {s : ℝ} (hs : 0 < s) (g : Scalar) :
    (∫ z, g (x+s • z)) = (s^3)⁻¹ * ∫ y, g y := by
  have hh := Measure.integral_comp_smul_of_nonneg (volume : Measure Point)
    (fun z => g (x+z)) s (hR := hs.le)
  rw [show Module.finrank ℝ Point = 3 by simp [Point],smul_eq_mul,integral_add_left_eq_self] at hh
  exact hh

def average (v : ℝ → Scalar) (x : Point) (s : ℝ) := ∫ y, v s y * kernel x s y

lemma rescale (v : ℝ → Scalar) (x : Point) {s : ℝ} (hs : 0 < s) :
    average v x s = ∫ z, v s (x+s • z)*density z := by
  unfold average
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 3 hs.ne'))
  rw [← change_variables x hs,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [scale _ _ hs]
  ring


lemma average_limit {v : ℝ → Scalar} (x : Point)
    (hv : ∀ᶠ s in 𝓝[>] (0:ℝ), Continuous (v s))
    (hx : ContinuousAt (Function.uncurry v) (0,x))
    {C : ℝ} (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y, ‖v s y‖ ≤ C) :
    Tendsto (average v x) (𝓝[>] 0) (𝓝 (v 0 x * mass)) := by
  have hlim : Tendsto (fun s : ℝ => ∫ z, v s (x+s • z)*density z)
      (𝓝[>] 0) (𝓝 (∫ z, v 0 x*density z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => C*density z)
    · filter_upwards [hv] with s hs
      exact (Continuous.mul (hs.comp (show Continuous (fun z : Point => x+s • z)
        by fun_prop)) density_cont).aestronglyMeasurable
    · filter_upwards [hb] with s hs
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ density z from (exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (hs _) (exp_pos _).le
    · exact density_integrable.const_mul C
    refine Eventually.of_forall fun z => ?_
    have ht : Tendsto (fun s : ℝ => (s,x+s • z)) (𝓝[>] 0) (𝓝 (0,x)) := by
      have hc : Continuous (fun s : ℝ => (s,x+s • z)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto (s := Ioi 0)
    exact (hx.tendsto.comp ht).mul_const _
  rw [integral_const_mul] at hlim
  exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun _ hs => (rescale v x hs).symm)

end Thermal
end Heat.Flows
