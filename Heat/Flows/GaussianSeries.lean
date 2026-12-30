module

public import Heat.Flows.GaussianPower
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {R : C(K,ℝ)} (T : C(K,ℝ)) {d : ℝ} (hd : 0 < d) (hR : ∀ x, 2*d ≤ R x)

open ContinuousMultilinearMap

def expansion (T : C(K,ℝ)) (hd : 0 < d) (hR : ∀ x, 2*d ≤ R x) : FormalMultilinearSeries ℝ C(K,ℝ) C(K,ℝ) :=
  fun n => term T hd hR n • ContinuousMultilinearMap.mkPiAlgebraFin ℝ n C(K,ℝ)

lemma term_bound (n : ℕ) : ‖term T hd hR n‖ ≤ d⁻¹ / d^n := by
  apply ((term T hd hR n).norm_le (by positivity)).mpr
  intro x
  change ‖coeff n (T x) (R x)‖ ≤ _
  rw [Real.norm_of_nonneg (coeff_nn ..),le_div_iff₀ (by positivity)]
  exact coeff_le n (T x) hd (hR x)

lemma positive_radius : 0 < (expansion T hd hR).radius := by
  let r : ℝ≥0 := ⟨d,hd.le⟩
  let C := max (1:ℝ) ‖(1:C(K,ℝ))‖
  apply lt_of_lt_of_le (show (0:ℝ≥0∞) < r from ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hd))
  refine FormalMultilinearSeries.le_radius_of_bound _ (d⁻¹*C) (fun n => ?_)
  have h₁ : ‖expansion T hd hR n‖ ≤ d⁻¹ / d^n * C :=
    (norm_smul_le (term T hd hR n)
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n C(K,ℝ))).trans (mul_le_mul (term_bound T hd hR n)
      ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (norm_nonneg _) (by positivity))
  change ‖expansion T hd hR n‖ * d^n ≤ _
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq (by field_simp)


lemma expansion_value {D : C(K,ℝ)} (hD : D ∈ Metric.eball 0 (expansion T hd hR).radius)
    (x : K) :
    (expansion T hd hR).sum D x = weight (T x) (R x-D x) := by
  have h := ((expansion T hd hR).hasSum hD).mapL (ContinuousMap.evalCLM ℝ x)
  refine h.unique ?_
  convert coeff_sum (T x) (R x) (D x) using 1
  funext n
  simp [expansion,ContinuousMultilinearMap.mkPiAlgebraFin_apply,List.ofFn_const,term]

include hd in
theorem kernel_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → C(K,ℝ)} {p : E} (ha : AnalyticAt ℝ A p) (hA : ∀ y, 2*d ≤ A p y) :
    ∃ F : E → C(K,ℝ), AnalyticAt ℝ F p ∧
      ∀ᶠ x in 𝓝 p, ∀ y, F x y = weight (T y) (A x y) := by
  let P := expansion T hd hA
  have hr : 0 < P.radius := positive_radius T hd hA
  let D := fun x => A p-A x
  have hd' : AnalyticAt ℝ D p := analyticAt_const.sub ha
  have he : D p = 0 := sub_self _
  have hm : AnalyticAt ℝ P.sum (D p) := he.symm ▸ (P.hasFPowerSeriesOnBall hr).analyticAt
  refine ⟨P.sum ∘ D,hm.comp hd',?_⟩
  have h : ∀ᶠ x in 𝓝 p, D x ∈ Metric.eball 0 P.radius := by
    apply hd'.continuousAt.eventually
    rw [he]
    exact Metric.eball_mem_nhds _ hr
  filter_upwards [h] with x hx
  intro y
  rw [Function.comp_apply]
  exact (expansion_value T hd hA hx y).trans (by simp [D])

end Thermal
end Heat.Flows
