module

public import Heat.Helmholtz.RealAxis
public import Heat.Helmholtz.CauchyLine

@[expose] public section

/-! A uniform Cauchy estimate on the compact family of real directions. The
radius in the result is exactly the given Euclidean radius. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

open Reg

variable {K : Set E} {r R μ : ℝ} {p v : Point} {f : Scalar} {P : Jets}

def directions (r : ℝ) := {v : Point | v ⬝ᵥ v ≤ r^2}

lemma compact_directions (hr : 0 < r) : IsCompact (directions r) := by
  apply (isCompact_closedBall (0:Point) r).of_isClosed_subset
  · apply isClosed_le _ continuous_const
    simp only [dot₃]
    fun_prop
  intro v hv
  change v ⬝ᵥ v ≤ r^2 at hv
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr.le]
  intro i
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ hr.le
  rw [sq_abs]
  rw [sq]
  apply le_trans _ hv
  exact Finset.single_le_sum (f := fun i => v i*v i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i) |>.trans_eq rfl

lemma newton_bound [CompactSpace K] (g : C(K,ℝ)) (hr : 0 < r)
    (hk : ∀ y ∈ K, r^2 < radius (embed p) y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ ball 0 r, ∀ z ∈ Metric.sphere (0:ℂ) 1,
      ‖complexNewton g p v z‖ ≤ M := by
  have hh : ContinuousOn (Function.uncurry (complexNewton g p))
      (directions r ×ˢ Metric.closedBall (0:ℂ) 1) := by
    intro x hx
    have hr' : x.1 ⬝ᵥ x.1 ≤ r^2 := hx.1
    have hz : ‖x.2‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx.2
    exact (newton_continuous g (fun _ hy => hr'.trans_lt (hk _ hy)) hz).continuousWithinAt
  obtain ⟨M,hM⟩ := ((compact_directions hr).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hh
  refine ⟨max M 0,le_max_right _ _,fun v hv z hz => ?_⟩
  exact (hM (v,z) ⟨(ball_zero.mp hv).2.le,Metric.sphere_subset_closedBall hz⟩).trans
    (le_max_left _ _)

theorem necessary (h : EigenOn (ball p R) f μ) (hP : HasFPowerSeriesAt f P p) :
    Growth P R := by
  intro r hr
  obtain ⟨s,hs,hS⟩ := exists_between hr.2
  obtain ⟨G,hG,hc,hk,he⟩ := compact_lift (hr.1.trans hs) hS h
  let K := tsupport (Reg.lap G)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (lap_compact hc)
  let g := restrictMap K (lap_continuous hG)
  have hi (y) (hy : y ∈ K) : r^2 < radius (embed p) y :=
    lt_of_lt_of_le (by have := hr.1; gcongr) (hk _ hy)
  obtain ⟨M,hM,hb⟩ := newton_bound g hr.1 hi
  refine ⟨M,hM,fun n v hv => ?_⟩
  have hh (y) (hy : y ∈ K) : v ⬝ᵥ v < radius (embed p) y :=
    (ball_zero.mp hv).2.trans (hi _ hy)
  have hq : AnalyticOnNhd ℂ (complexNewton g p v) (Metric.closedBall 0 1) := by
    intro z hz
    exact newton_analytic g hh (by simpa [Metric.mem_closedBall] using hz)
  have ht : Tendsto (fun t : ℝ => p+t • v) (𝓝 0) (𝓝 p) := by
    simpa using (show ContinuousAt (fun t : ℝ => p+t • v) 0 by fun_prop).tendsto
  apply direction_bound hP hq (hb v hv) _ n
  filter_upwards [ht.eventually he,Metric.ball_mem_nhds (0:ℝ) one_pos] with t ht' h₁
  have hz : ‖(t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]
    rw [Metric.mem_ball,dist_zero_right] at h₁
    exact h₁.le
  exact (congrArg Complex.ofReal ht'.symm).trans (newton_on_axis hG hc hh hz).symm

end Heat.Helmholtz.Taylor
