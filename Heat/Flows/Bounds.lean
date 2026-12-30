module

public import Heat.Flows.Plane
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-- The coordinate formula defines a bounded set in the product metric. -/
theorem bounded_physical_ball (p : Point) (r : ℝ) : Bornology.IsBounded (ball p r) := by
  apply (Metric.isBounded_closedBall (x := p) (r := r)).subset
  intro q hq
  have h := hq.2
  simp only [Set.mem_ofPred_eq] at h
  rw [Metric.mem_closedBall,dist_pi_le_iff hq.1.le]
  intro i
  rw [Real.dist_eq]
  have hh : (q i - p i)^2 < r^2 := by
    fin_cases i
    · change (q 0 - p 0)^2 < r^2
      linarith [sq_nonneg (q 1-p 1),sq_nonneg (q 2-p 2)]
    · change (q 1 - p 1)^2 < r^2
      linarith [sq_nonneg (q 0-p 0),sq_nonneg (q 2-p 2)]
    · change (q 2 - p 2)^2 < r^2
      linarith [sq_nonneg (q 0-p 0),sq_nonneg (q 1-p 1)]
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hh.le) hq.1.le

theorem shift_nonvanishing {B : Set Point} (hb : Bornology.IsBounded B)
    {f : Scalar} (hf : Continuous f) :
    ∃ d : ℝ, ∀ p ∈ B, f p + d ≠ 0 := by
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C+1,fun x hx => ?_⟩
  have h : ‖f x‖ ≤ C := hC _ (subset_closure hx)
  rw [Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).1]


end Heat.Flows
