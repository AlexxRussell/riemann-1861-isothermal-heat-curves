module

public import Heat.Helmholtz.Growth
public import Mathlib.Analysis.Analytic.OfScalars

@[expose] public section

/-! Continue identities between dilation series from the germ to the entire
real ball. Only one-variable analytic continuation is needed here. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

open scoped NNReal ENNReal

variable {x : Point} {R s : ℝ}

lemma dilate_more (hx : x ∈ ball 0 R) :
    ∃ s > 1, ∀ t : ℝ, |t| ≤ s → t • x ∈ ball 0 R := by
  have hi : ∀ᶠ t : ℝ in 𝓝 1, t • x ∈ ball 0 R :=
    (show ContinuousAt (fun t : ℝ => t • x) 1 by fun_prop)
      ((open_ball _ _).mem_nhds (by simpa using hx))
  obtain ⟨s,hs,hh⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi (1:ℝ)) (a := 1))).and
    (hi.filter_mono nhdsWithin_le_nhds)).exists
  have hp : 1 < s := hs
  have hz : 0 ≤ x ⬝ᵥ x := by
    simp only [dot₃]
    nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  refine ⟨s,hp,fun t ht => ?_⟩
  rw [ball_zero] at hh ⊢
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,← sq] at hh ⊢
  refine ⟨hh.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hz) hh.2⟩
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ht _

lemma line_analytic {a : ℕ → ℝ} {f : ℝ → ℝ} (hs : 0 < s)
    (h : ∀ t : ℝ, |t| ≤ s → HasSum (fun n => t^n * a n) (f t)) :
    AnalyticOnNhd ℝ f (Ioo (-s) s) := by
  let Q := FormalMultilinearSeries.ofScalars ℝ a
  let r : ℝ≥0 := ⟨s,hs.le⟩
  have hQ : (r:ℝ≥0∞) ≤ Q.radius := by
    apply Q.le_radius_of_summable_norm
    have he := (h s (abs_of_pos hs).le).summable.norm
    refine he.congr fun n => ?_
    simp only [Q,r,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,Real.norm_eq_abs,
      abs_of_pos hs,mul_comm]
    rfl
  have hq : 0 < Q.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr (show 0 < r from NNReal.coe_pos.mp hs)) hQ
  intro t ht
  have ht' : t ∈ Metric.eball (0:ℝ) Q.radius := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right,Real.norm_eq_abs]
    apply lt_of_lt_of_le _ hQ
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff hs |>.mpr (abs_lt.mpr ht)
  apply ((Q.hasFPowerSeriesOnBall hq).analyticAt_of_mem ht').congr
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  rw [← (h u (abs_lt.mpr hu).le).tsum_eq]
  apply tsum_congr
  intro n
  simp [Q,smul_eq_mul,mul_comm]

end Heat.Helmholtz.Taylor
