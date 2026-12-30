module

public import Heat.Flows.TransportLine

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


def Controlled (f : ℝ → E) (x : ℝ) :=
  ∃ b r : ℝ, 0 < b ∧ 0 < r ∧ ∀ᶠ y in 𝓝 x, SmoothAt f y ∧ ∀ n, Estimate f y b r n

lemma Along.bounds [CompleteSpace E] (h : Along C f x) (hc : AnalyticAt ℝ C x) :
    Controlled f x := by
  obtain ⟨a,r,ha,hr,he⟩ := analytic_estimate hc
  have hb : 0 < ‖f x‖ + 1 := by positivity
  have hl : ∀ᶠ y in 𝓝 x, ‖f y‖ < ‖f x‖ + 1 :=
    (h.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds (by simp)))
  refine ⟨_,a+r,hb,by positivity,?_⟩
  filter_upwards [he,hl,hc.eventually_analyticAt,eventually_eventually_nhds.mpr h]
    with y hy hly hcy hh
  refine ⟨Along.smooth hh hcy,along_estimate hcy hh (fun i => ?_) hly.le
    (by positivity) (le_add_of_nonneg_right hr.le)⟩
  exact (hy i).mono ha.le hr.le (le_add_of_nonneg_left ha.le)

lemma Controlled.apply [CompleteSpace F] (hf : Controlled f x) (ha : AnalyticAt ℝ A x) :
    Controlled (fun z => A z (f z)) x := by
  obtain ⟨a,r,ha₀,hr,hA⟩ := analytic_estimate ha
  obtain ⟨b,s,hb,hs,hf⟩ := hf
  refine ⟨a*b,2*(r+s),by positivity,by positivity,?_⟩
  filter_upwards [hA,hf,ha.eventually_analyticAt] with y hy hfy hay
  have hsa : SmoothAt A y := fun _ => hay.contDiffAt
  refine ⟨fun n => (hsa n).clm_apply (hfy.1 n),fun n => ?_⟩
  have he := estimate_apply (n := n) hsa hfy.1
    (fun i _ => (hy i).mono ha₀.le hr.le (le_add_of_nonneg_right hs.le))
    (fun i _ => (hfy.2 i).mono hb.le hs.le (le_add_of_nonneg_left hr.le))
  refine he.trans ?_
  have hk : ((n+1 : ℕ) : ℝ) ≤ 2^n := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self)
  rw [Nat.factorial_succ,Nat.cast_mul,mul_pow]
  calc
    _ ≤ a*b*(r+s)^n*(2^n*(n.factorial : ℝ)) := by gcongr
    _ = _ := by ring

end Transport
end Heat.Flows
