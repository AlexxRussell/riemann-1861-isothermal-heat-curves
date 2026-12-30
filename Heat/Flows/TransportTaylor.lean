module

public import Heat.Flows.TransportGrowth
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transport
open Metric
open scoped Interval ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E →L[ℝ] F} {C : ℝ → E →L[ℝ] E} {f : ℝ → E}
    {J : Set ℝ} {x y : ℝ} {n : ℕ}


variable {g : ℝ → ℝ}

def Vanish (g : ℝ → ℝ) (x : ℝ) := ∀ n : ℕ, iteratedDeriv n g x = 0

lemma Vanish.zero (h : Vanish g x) : g x = 0 := by simpa using h 0

lemma Vanish.bound {b r : ℝ} (h : Vanish g x) (hxy : x ≠ y)
    (he : ∀ z ∈ uIcc x y, SmoothAt g z ∧ ∀ n, Estimate g z b r n)
    (n : ℕ) : |g y| ≤ b*(r*|y-x|)^(n+1) := by
  have hs : ContDiffOn ℝ (n+1) g (uIcc x y) := fun z hz => by
    simpa using ((he z hz).1 (n+1)).contDiffWithinAt (s := uIcc x y)
  obtain ⟨z,hz,ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hxy hs
  have hx : x ∈ uIcc x y := left_mem_uIcc
  have ht₀ : taylorWithinEval g n (uIcc x y) x y = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy) ((he _ hx).1 i) hx,
      h i,smul_zero]
  rw [ht₀,sub_zero] at ht
  have hd := (he z (uIoo_subset_uIcc_self hz)).2 (n+1)
  rw [Estimate,Real.norm_eq_abs] at hd
  rw [ht,abs_div,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (n+1).factorial : (0:ℝ) ≤ _),
    div_le_iff₀ (by positivity),mul_pow]
  exact (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ |y-x|^(n+1))).trans_eq (by ring)

lemma Vanish.local_zero (h : Vanish g x) (hc : Controlled g x) :
    ∀ᶠ y in 𝓝 x, g y = 0 := by
  obtain ⟨b,r,hb,hr,he⟩ := hc
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp he
  have h₁ : ∀ᶠ y in 𝓝 x, r*|y-x| < 1 := by
    have ht : ContinuousAt (fun y => r*|y-x|) x := by fun_prop
    exact ht.eventually (gt_mem_nhds (by simp))
  filter_upwards [h₁,Metric.ball_mem_nhds x hδ] with y hy hy'
  by_cases hxy : x = y
  · exact hxy ▸ h.zero
  have hyz (z : ℝ) (hz : z ∈ uIcc x y) : z ∈ ball x δ := by
    rw [mem_ball,Real.dist_eq] at hy' ⊢
    exact lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hz) hy'
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hy
  have ht := (hp.comp (tendsto_add_atTop_nat 1)).const_mul b
  rw [mul_zero] at ht
  exact abs_nonpos_iff.mp (ge_of_tendsto' ht fun n =>
    h.bound hxy (fun z hz => hd (hyz z hz)) n)

end Transport
end Heat.Flows
