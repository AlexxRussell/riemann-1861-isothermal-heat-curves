module

public import Heat.Helmholtz.Growth
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-! Sharp coefficient control from holomorphic extension in each real
direction. Only the radial scalar is complexified. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {P : Jets} {p v : Point} {f : Scalar} {q : ℂ → ℂ}

def rayMap (v : Point) := ContinuousLinearMap.toSpanSingleton ℝ v

lemma along_line (h : HasFPowerSeriesAt f P p) (v : Point) :
    HasFPowerSeriesAt (fun t : ℝ => (f (p+t • v) : ℂ))
      (Complex.ofRealCLM.compFormalMultilinearSeries
        (P.compContinuousLinearMap (rayMap v))) 0 := by
  have hr : HasFPowerSeriesAt P.sum P (rayMap v 0) := by
    rw [map_zero]
    exact ⟨_,P.hasFPowerSeriesOnBall h.radius_pos⟩
  obtain ⟨r,hh⟩ := hr.compContinuousLinearMap
  have hc : HasFPowerSeriesAt (Complex.ofRealCLM ∘ P.sum ∘ rayMap v)
      (Complex.ofRealCLM.compFormalMultilinearSeries
        (P.compContinuousLinearMap (rayMap v))) 0 :=
    ⟨r,Complex.ofRealCLM.comp_hasFPowerSeriesOnBall hh⟩
  apply hc.congr
  have ht : Tendsto (rayMap v) (𝓝 0) (𝓝 0) := by
    simpa using (rayMap v).continuous.continuousAt (x := 0) |>.tendsto
  filter_upwards [ht.eventually h.eventually_hasSum] with t he
  exact congrArg Complex.ofReal he.tsum_eq

lemma directional_coeff (h : HasFPowerSeriesAt f P p) (hq : AnalyticAt ℂ q 0)
    (he : ∀ᶠ t : ℝ in 𝓝 0, (f (p+t • v):ℂ) = q t) (n : ℕ) :
    (piece P n v:ℂ) = iteratedDeriv n q 0 / (n.factorial:ℂ) := by
  let Q := FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n q 0 / n.factorial)
  have hs : HasFPowerSeriesAt q (Q.restrictScalars ℝ) (Complex.ofRealCLM 0) := by
    rw [map_zero]
    exact hq.hasFPowerSeriesAt.restrictScalars
  have hh := (along_line h v).eq_formalMultilinearSeries_of_eventually
    hs.compContinuousLinearMap he
  have hd := congrArg (fun S : FormalMultilinearSeries ℝ ℝ ℂ => S n (fun _ => (1:ℝ))) hh
  change (P n (fun _ => (1:ℝ) • v):ℂ) = Q n (fun _ => ((1:ℝ):ℂ)) at hd
  simpa [piece,diag,Q] using hd

lemma direction_bound {M : ℝ} (h : HasFPowerSeriesAt f P p)
    (hq : AnalyticOnNhd ℂ q (Metric.closedBall 0 1))
    (hb : ∀ z ∈ Metric.sphere (0:ℂ) 1, ‖q z‖ ≤ M)
    (he : ∀ᶠ t : ℝ in 𝓝 0, (f (p+t • v):ℂ) = q t) (n : ℕ) :
    ‖piece P n v‖ ≤ M := by
  have hc : DiffContOnCl ℂ q (Metric.ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    exact hq.differentiableOn.mono Metric.closure_ball_subset_closedBall
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos hc hb
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [← Complex.norm_real,directional_coeff h (hq 0 (Metric.mem_closedBall_self zero_le_one)) he n,
    norm_div,Complex.norm_natCast,div_le_iff₀ hn,mul_comm M]
  simpa using hd

end Heat.Helmholtz.Taylor
