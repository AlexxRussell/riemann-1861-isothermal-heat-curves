module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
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
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : D → E} {x : D} {P : FormalMultilinearSeries ℝ D E} {R : ℝ≥0∞}

/-- A single majorant for the coefficients of Taylor series recentered
throughout a smaller ball. -/
theorem uniform_shift {r : ℝ≥0} (hr : ↑r + (r : ℝ≥0∞) < P.radius) :
    ∃ C : ℝ≥0, ∀ x : D, ‖x‖₊ ≤ r → ∀ n : ℕ, ‖P.changeOrigin x n‖₊ * r^n ≤ C := by
  let A (k : ℕ) := Σ l : ℕ, {s : Finset (Fin (k+l)) // s.card = l}
  let M (k : ℕ) (s : A k) : ℝ≥0 := ‖P (k+s.1)‖₊ * r^s.1 * r^k
  have hm : Summable fun k => ∑' s, M k s :=
    (NNReal.summable_sigma.mp (P.changeOriginSeries_summable_aux₁ hr)).2
  refine ⟨∑' k, ∑' s, M k s,fun z hz k => ?_⟩
  have hz' : (‖z‖₊ : ℝ≥0∞) < P.radius :=
    (ENNReal.coe_le_coe.mpr hz).trans_lt ((le_add_right le_rfl).trans_lt hr)
  refine le_trans ?_ (hm.le_tsum k (fun _ _ => zero_le))
  refine (mul_le_mul_of_nonneg_right (P.nnNorm_changeOrigin_le k hz') (show 0 ≤ r^k from zero_le)).trans ?_
  rw [← NNReal.tsum_mul_right]
  have h₀ : Summable (M k) :=
    (NNReal.summable_sigma.mp (P.changeOriginSeries_summable_aux₁ hr)).1 k
  have h₁ (s : A k) : ‖P (k+s.1)‖₊ * ‖z‖₊^s.1 * r^k ≤ M k s := by
    unfold M
    gcongr
  exact (NNReal.summable_of_le h₁ h₀).tsum_le_tsum h₁ h₀

variable [CompleteSpace E]

theorem series_factorial (h : HasFPowerSeriesOnBall F P x R) (n : ℕ) :
    ‖iteratedFDeriv ℝ n F x‖ ≤ (n.factorial : ℝ) * ‖P n‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [h.iteratedFDeriv_eq_sum_of_completeSpace v]
  refine (norm_sum_le _ _).trans ?_
  have he (σ : Equiv.Perm (Fin n)) :
      ‖P n (fun i => v (σ i))‖ ≤ ‖P n‖ * ∏ i, ‖v i‖ := by
    have he := (P n).le_opNorm (fun i => v (σ i))
    rwa [Equiv.prod_comp σ (fun i => ‖v i‖)] at he
  refine (Finset.sum_le_sum (fun σ _ => he σ)).trans ?_
  simp [Fintype.card_perm,mul_assoc]


theorem analytic_bounds (h : AnalyticAt ℝ F x) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ᶠ y in 𝓝 x,
      ∀ n : ℕ, ‖iteratedFDeriv ℝ n F y‖ ≤ C * A^n * n.factorial := by
  obtain ⟨P,R,hP⟩ := h
  obtain ⟨d,hpos,hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.r_pos
  let r := d/2
  have hr : 0 < r := half_pos (ENNReal.coe_pos.mp hpos)
  have hr' : (r : ℝ≥0∞) + r < R := by rw [← ENNReal.coe_add,show r+r=d from add_halves d];exact hd
  obtain ⟨M,hM⟩ := uniform_shift (hr'.trans_le hP.r_le)
  have hr₀ : 0 < (r : ℝ) := hr
  refine ⟨M+1,(r:ℝ)⁻¹,by positivity,by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr₀] with y hy n
  have hz : ‖y-x‖₊ ≤ r := by
    rw [Metric.mem_ball,dist_eq_norm] at hy
    exact hy.le
  have hz' : (‖y-x‖₊ : ℝ≥0∞) < R :=
    (ENNReal.coe_le_coe.mpr hz).trans_lt ((le_add_right le_rfl).trans_lt hr')
  have he := series_factorial (hP.changeOrigin hz') n
  rw [add_sub_cancel] at he
  have hq : ‖P.changeOrigin (y-x) n‖ * (r:ℝ)^n ≤ M := by
    exact_mod_cast hM (y-x) hz n
  refine he.trans ?_
  rw [mul_comm _ (n.factorial:ℝ),inv_pow,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hr₀ _)).mpr
    (hq.trans (le_add_of_nonneg_right zero_le_one))) (by positivity)

end

end Thermal

end Heat.Flows
