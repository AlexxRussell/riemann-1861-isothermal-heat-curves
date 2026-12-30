module

public import Heat.Helmholtz.Kernel
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! The negative Laplacian of the regularized kernel is an approximate
identity up to a fixed positive normalization. The normalization need
never be evaluated. -/

noncomputable section
namespace Heat.Helmholtz.Reg
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


lemma finrank_four : Module.finrank ℝ E = 4 := by simp [E]

lemma norm_sq_le (z : E) : ‖z‖^2 ≤ radius 0 z := by
  have h : ‖z‖ ≤ √(radius 0 z) := by
    rw [pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
    intro i
    apply le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    have he := Finset.single_le_sum (f := fun j => (z j-(0:E) j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [radius] using he
  exact (pow_le_pow_left₀ (norm_nonneg z) h 2).trans_eq (sq_sqrt (radius_nonneg _ _))

lemma density_integrable : Integrable density := by
  have h : Integrable (fun z : E => ((1:ℝ)+‖z‖^2)^(-(6:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [finrank_four]; norm_num)
  refine h.mono' density_cont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (density_pos z).le,show -(6:ℝ)/2 = -↑(3:ℕ) by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_natCast,density,inv_pow]
  have hle : 1 + ‖z‖^2 ≤ 1 + radius 0 z := by linarith only [norm_sq_le z]
  exact inv_anti₀ (by positivity : (0:ℝ) < (1+‖z‖^2)^3)
    (pow_le_pow_left₀ (by positivity) hle 3)

def mass := ∫ z, density z

theorem mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_ne_zero density_cont density_integrable
    (fun z => (density_pos z).le) (density_pos 0).ne'

variable {f : Field} {ε : ℝ}

lemma change_variables (x : E) (hε : 0 < ε) (g : Field) :
    (∫ z, g (x+ε • z)) = (ε^4)⁻¹ * ∫ y, g y := by
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun z => g (x+z)) ε (hR := hε.le)
  rw [finrank_four,smul_eq_mul,integral_add_left_eq_self] at he
  exact he

theorem scaled_green (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (x : E) (hε : 0 < ε) :
    (∫ y, lap f y * kernel x ε y) = -8 * ∫ z, f (x+ε • z)*density z := by
  rw [green hf hc (kernel_smooth x hε)]
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 4 hε.ne'))
  rw [← change_variables x hε,← mul_assoc,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [lap_scale x z hε]
  ring

theorem green_limit (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : E) :
    Tendsto (fun ε => ∫ y, lap f y * kernel x ε y)
      (𝓝[>] (0:ℝ)) (𝓝 (-8 * (f x * mass))) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf.continuous
  have hlim : Tendsto (fun ε : ℝ => ∫ z, f (x+ε • z)*density z)
      (𝓝[>] 0) (𝓝 (∫ z, f x*density z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => C*density z)
    · exact Eventually.of_forall fun ε => (Continuous.mul (hf.continuous.comp
        (show Continuous (fun z : E => x+ε • z) by fun_prop)) density_cont).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun z => ?_
      rw [norm_mul,Real.norm_of_nonneg (density_pos z).le]
      exact mul_le_mul_of_nonneg_right (hC _) (density_pos z).le
    · exact density_integrable.const_mul C
    · refine Eventually.of_forall fun z => ?_
      have ht : Tendsto (fun ε : ℝ => x+ε • z) (𝓝[>] 0) (𝓝 x) := by
        simpa using (show Continuous (fun ε : ℝ => x+ε • z) by fun_prop).continuousAt
          (x := 0) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
      exact (hf.continuous.continuousAt.tendsto.comp ht).mul tendsto_const_nhds
  rw [integral_const_mul] at hlim
  refine (tendsto_const_nhds.mul hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (scaled_green hf hc x hε).symm

end Heat.Helmholtz.Reg
