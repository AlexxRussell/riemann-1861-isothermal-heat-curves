module

public import Heat.Helmholtz.GermOrder

@[expose] public section

/-! An analytic scalar with vanishing jets of every order is zero
as a germ, by restriction to line segments and analytic continuation. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Order

open Bivariate


variable {p : Labels} {F : Labels → ℝ}

def ray (p v : Labels) (t : ℝ) := p + t • v

@[simp] lemma ray_zero (p v : Labels) : ray p v 0 = p := by simp [ray]

lemma ray_derivative (p v : Labels) (t : ℝ) : HasDerivAt (ray p v) v t := by
  have hh := ((hasDerivAt_id' t).smul_const v).const_add p
  rwa [one_smul] at hh

lemma ray_analytic (p v : Labels) (t : ℝ) : AnalyticAt ℝ (ray p v) t := by
  unfold ray
  fun_prop

lemma on_ray (hF : AnalyticAt ℝ F p) (v : Labels) {n : ℕ}
    (h : atPoint hF ∈ vanish p n) : iteratedDeriv n (F ∘ ray p v) 0 = 0 := by
  induction n generalizing F with
  | zero =>
    rw [iteratedDeriv_zero,Function.comp_apply,ray_zero]
    exact zero_jet.mp h
  | succ n ih =>
    have h₀ : Tendsto (ray p v) (𝓝 0) (𝓝 p) := by
      simpa using (ray_derivative p v 0).continuousAt.tendsto
    have he : deriv (F ∘ ray p v) =ᶠ[𝓝 0] (step v F) ∘ ray p v := by
      filter_upwards [h₀.eventually hF.eventually_analyticAt] with t ht
      exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (ray_derivative p v t)).deriv
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq n]
    exact ih (step_analytic hF v) (lower h v)

lemma near_ray (hF : AnalyticAt ℝ F p) (v : Labels)
    (h : ∀ n, atPoint hF ∈ vanish p n) : ∀ᶠ t in 𝓝 (0 : ℝ), (F ∘ ray p v) t = 0 := by
  have hf : AnalyticAt ℝ (F ∘ ray p v) 0 :=
    (show AnalyticAt ℝ F (ray p v 0) by simpa).comp (ray_analytic _ _ _)
  rw [← analyticOrderAt_eq_top,ENat.eq_top_iff_forall_ge]
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  exact fun i _ => on_ray hF v (h i)

theorem separated (f : germs p) (h : ∀ n, f ∈ vanish p n) : f = 0 := by
  obtain ⟨F,hF,rfl⟩ := rep f
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp hF.eventually_analyticAt
  apply (zero_iff hF).mpr
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  let v := q-p
  have h₁ : ray p v 1 = q := by simp [ray,v]
  have ht : AnalyticOnNhd ℝ (F ∘ ray p v) (Icc 0 1) := by
    intro t htt
    have hm : ray p v t ∈ Metric.ball p r := by
      rw [ray,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg htt.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) htt.2).trans_lt (by
        simpa [v,Metric.mem_ball,dist_eq_norm] using hq)
    exact (ha hm).comp (ray_analytic _ _ _)
  have hh := ht.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) (near_ray hF v h) (right_mem_Icc.mpr zero_le_one)
  simpa only [Function.comp_apply,h₁,Pi.zero_apply] using hh

end Order

end Heat.Helmholtz.Fiber
