module

public import Heat.Flows.SurfaceIntegral

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Transnormal.Surface Split

/-- Analytic divided difference `(exp z - 1) / z = ∑ z^n / (n+1)!`. -/
def expRatio (z : ℝ) : ℝ := ∑' n : ℕ, z ^ n / ((n + 1).factorial : ℝ)

lemma expRatio_summable (z : ℝ) : Summable (fun n : ℕ => z ^ n / ((n + 1).factorial : ℝ)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => |z| ^ n / (n.factorial : ℝ)) ?_ ?_
  · exact Real.summable_pow_div_factorial |z|
  intro n
  rw [norm_div,norm_pow,Real.norm_eq_abs,RCLike.norm_natCast]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) n)
    (Nat.cast_pos.mpr n.factorial_pos) (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ n)))

lemma expRatio_mul (z : ℝ) : z * expRatio z = exp z - 1 := by
  have he : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ)) (exp z) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z
  have h1 : HasSum (fun n : ℕ => z ^ (n + 1) / ((n + 1).factorial : ℝ)) (exp z - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr he
  have h2 : HasSum (fun n : ℕ => z * (z ^ n / ((n + 1).factorial : ℝ)))
      (z * expRatio z) := (expRatio_summable z).hasSum.mul_left z
  have h3 : (fun n : ℕ => z * (z ^ n / ((n + 1).factorial : ℝ))) =
      fun n : ℕ => z ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    funext n; rw [pow_succ']; ring
  rw [h3] at h2
  exact h2.unique h1

lemma expRatio_analytic : AnalyticOnNhd ℝ expRatio univ := by
  let P : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun n => ((n + 1).factorial : ℝ)⁻¹)
  have hrad : P.radius = ⊤ := by
    apply eq_top_iff.mpr
    apply le_of_forall_lt
    intro r hr
    cases r with
    | top => simp at hr
    | coe s =>
      refine lt_of_lt_of_le (b := ((s + 1 : NNReal) : ENNReal)) (by exact_mod_cast lt_add_one s) ?_
      apply P.le_radius_of_summable_norm
      refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
        (Real.summable_pow_div_factorial ((s + 1 : NNReal) : ℝ))
      intro n
      rw [FormalMultilinearSeries.ofScalars_norm,norm_inv,Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial),NNReal.coe_add,NNReal.coe_one,
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (Nat.cast_pos.mpr n.factorial_pos)
          (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ n))))
        (by positivity)
  have hps : HasFPowerSeriesOnBall expRatio P 0 ⊤ := by
    refine ⟨?_,ENNReal.zero_lt_top,?_⟩
    · rw [hrad]
    · intro z _
      rw [zero_add]
      exact (expRatio_summable z).hasSum.congr_fun fun n => by
        simp [P,div_eq_mul_inv]
  intro z _
  exact hps.analyticAt_of_mem (by simp)

/-- Entire strictly increasing factor `W` solving
`W'(t) (c t + d) = λ W(t) (1 + exp(-2t))` with `s₀ = -d/c` and
`λ = c / (1 + exp(-2 s₀))`. -/
lemma third_factor {c d : ℝ} (hc : c ≠ 0) :
    ∃ W : ℝ → ℝ, AnalyticOnNhd ℝ W univ ∧ (∀ t, 0 < deriv W t) ∧ StrictMono W ∧
      ∀ t, deriv W t * (c * t + d) =
        (c / (1 + exp (-2 * (-d / c)))) * W t * (1 + exp (-2 * t)) := by
  let s₀ : ℝ := -d / c
  let denom : ℝ := 1 + exp (-2 * s₀)
  have hd_pos : 0 < denom := by unfold denom; positivity
  let φ : ℝ → ℝ := fun t => -(2 * exp (-2 * s₀) / denom) * expRatio (-2 * (t - s₀))
  have hφ : AnalyticOnNhd ℝ φ univ := fun t _ =>
    analyticAt_const.mul ((expRatio_analytic _ (mem_univ _)).comp
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))
  let I : ℝ → ℝ := primitive s₀ φ
  have hI : AnalyticOnNhd ℝ I univ :=
    integral isOpen_univ isPreconnected_univ (mem_univ s₀) hφ
  let W : ℝ → ℝ := fun t => (t - s₀) * exp (I t)
  have hW : AnalyticOnNhd ℝ W univ := fun t _ =>
    (analyticAt_id.sub analyticAt_const).mul (hI t (mem_univ t)).rexp
  have hmul_φ (t : ℝ) : (t - s₀) * φ t = (exp (-2 * t) - exp (-2 * s₀)) / denom := by
    have he := expRatio_mul (-2 * (t - s₀))
    have hpow : exp (-2 * (t - s₀)) * exp (-2 * s₀) = exp (-2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdne := hd_pos.ne'
    change (t - s₀) * (-(2 * exp (-2 * s₀) / denom) * expRatio (-2 * (t - s₀))) = _
    rw [show (t - s₀) * (-(2 * exp (-2 * s₀) / denom) * expRatio (-2 * (t - s₀))) =
        (exp (-2 * s₀) * (-2 * (t - s₀) * expRatio (-2 * (t - s₀)))) / denom by ring,
      he,mul_sub,mul_one,mul_comm (exp (-2 * s₀)),hpow]
  have hderiv (t : ℝ) : deriv W t = ((1 + exp (-2 * t)) / denom) * exp (I t) := by
    have hIt : HasDerivAt I (φ t) t :=
      primitive_deriv isOpen_univ isPreconnected_univ (mem_univ s₀) hφ.continuousOn (mem_univ t)
    have hWt : HasDerivAt W (1 * exp (I t) + (t - s₀) * (exp (I t) * φ t)) t :=
      ((hasDerivAt_id' t).sub_const s₀).mul hIt.exp
    rw [hWt.deriv]
    have hdne := hd_pos.ne'
    have hm := hmul_φ t
    have h1 : 1 + (t - s₀) * φ t = (1 + exp (-2 * t)) / denom := by
      rw [hm]; unfold denom; field_simp; ring
    linear_combination exp (I t) * h1
  have hpos (t : ℝ) : 0 < deriv W t := by
    rw [hderiv t]
    positivity
  have hmono : StrictMono W :=
    strictMono_of_deriv_pos hpos
  refine ⟨W,hW,hpos,hmono,fun t => ?_⟩
  rw [hderiv t]
  have hcd : c * t + d = c * (t - s₀) := by unfold s₀; field_simp; ring
  rw [hcd]
  change (1 + exp (-2 * t)) / denom * exp (I t) * (c * (t - s₀)) =
    c / denom * ((t - s₀) * exp (I t)) * (1 + exp (-2 * t))
  ring

end TranslationODE
end Heat.Flows
