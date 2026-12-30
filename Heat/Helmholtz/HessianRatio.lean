module

public import Heat.Helmholtz.InverseGeneric
public import Heat.Helmholtz.ConicPropagation

@[expose] public section

/-! The singular Hessian direction is locally constant unless it is moving somewhere. -/

noncomputable section
namespace Heat.Helmholtz.Branch
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Bivariate (step step_analytic step_second normal_steps normal_coord discriminant)
open Fiber (PlaneProfile PlaneAtlas)
open Heat.Helmholtz.Invertible (GraphAt Patch)

variable {p : Point} {a b c : Scalar} {F A : Labels → ℝ} {v w z : Labels}
  {B : Set Point} {μ ν σ : ℝ} {N : Labels → Point} {i : Fin 3}


lemma singular (hp : PlaneProfile a b c μ ν σ p i N A F)
    (ho : IsOpen B) (hx : p ∈ B)
    (hn : ¬ ∃ x ∈ B, ∃ G, GraphAt a b c G x) :
    ∀ᶠ z in 𝓝 (pair a b p), Null.detH F z = 0 := by
  apply hp.chart.toSubmersion.recover
  filter_upwards [hp.near,ho.eventually_mem hx] with y hy hB
  exact not_not.mp fun hd => hn ⟨y,hB,F,hy.analytic,hy.represents,hd⟩

lemma still (hp : PlaneProfile a b c μ ν σ p i N A F)
    (ho : IsOpen B) (hx : p ∈ B)
    (hn : ¬ ∃ x ∈ B, Umbilic.MovingAt a b c x)
    (hs : ∀ᶠ z in 𝓝 (pair a b p), Null.detH F z = 0)
    (hv : Symbol.Ordered v w) (he : step v (step v F) (pair a b p) ≠ 0) :
    ∃ k : ℝ, ∀ᶠ z in 𝓝 (pair a b p), Symbol.direction F v w z = k := by
  have hd := (step_analytic (step_analytic hp.analytic v) v)
  have ha : AnalyticAt ℝ (Symbol.direction F v w) (pair a b p) :=
    (step_analytic (step_analytic hp.analytic w) v).div hd he
  have hf : ∀ᶠ z in 𝓝 (pair a b p), fderiv ℝ (Symbol.direction F v w) z = 0 := by
    apply hp.chart.toSubmersion.recover
    have ht := hp.chart.toSubmersion.pair_cont
    filter_upwards [hp.near,ho.eventually_mem hx,ht.eventually (eventually_eventually_nhds.mpr hs),
      ht.eventually (hd.continuousAt.eventually_ne he)] with y hy hB hs he
    exact not_not.mp fun h => hn ⟨y,hB,F,v,w,hy.analytic,hy.represents,hv,hs,he,h⟩
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hf)
  obtain ⟨k,hk⟩ := Metric.isOpen_ball.exists_is_const_of_fderiv_eq_zero
    (convex_ball _ r).isPreconnected (f := Symbol.direction F v w)
    (fun _ hy => (hh hy).1.differentiableAt.differentiableWithinAt) (fun _ hy => (hh hy).2)
  exact ⟨k,(Metric.eventually_nhds_iff.mpr ⟨r,hr,fun y hy => hk y hy⟩)⟩

end Heat.Helmholtz.Branch
