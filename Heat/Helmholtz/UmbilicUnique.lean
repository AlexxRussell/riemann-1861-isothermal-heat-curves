module

public import Heat.Helmholtz.UmbilicDense

@[expose] public section

/-! Generic jet determination in a moving rank-one graph chart. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


variable {a b c : Scalar} {μ ν σ : ℝ} {B : Set Point}

lemma chart_open (ht : Triple B a b c μ ν σ) (ho : IsOpen B) {p : Point}
    (hx : p ∈ B) (hm : MovingAt a b c p) : ∀ᶠ z in 𝓝 p, MovingAt a b c z := by
  obtain ⟨F,v,w,hf,hg,h⟩ := hm
  have hp := (Null.ana_pair (Reg.eigen_analytic ho ht.first _ hx)
    (Reg.eigen_analytic ho ht.second _ hx)).continuousAt
  filter_upwards [hp.eventually hf.eventually_analyticAt,eventually_eventually_nhds.mpr hg,
    hp.eventually (moving_near hf h)] with z hf hg h
  exact ⟨F,v,w,hf,hg,h⟩

theorem generic_moving (ht : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : RankCase B a b c 3) :
    Generic B (fun x => MovingAt a b c x → Seed ho ht x) := by
  have hn := (rank_tests ht ho hc hr.1.2.2 hr.2.1.1).2.2.mp hr.2.2
  have ha := Reg.eigen_analytic ho ht.first
  have hb := Reg.eigen_analytic ho ht.second
  have hw := generic_nonzero ho hc (f := wedge a b)
    (fun x hx => anaWedge (ha _ hx) (hb _ hx)) hn
  have hg := (Symbol.deviation_nonzero ho hc ht hr).and hw
  let P (x : Point) := MovingAt a b c x → Seed ho ht x
  suffices Generic B (fun x => ∀ᶠ y in 𝓝 x, P y) from
    this.imp fun _ _ h => h.self_of_nhds
  apply Fiber.refine_dense ho hg (fun _ h => eventually_eventually_nhds.mpr h)
  intro x hx he
  have hd : AnalyticAt ℝ (Symbol.deviation a b) x :=
    anaCross (anaGram (ha _ hx) (hb _ hx)) (anaFirst (ha _ hx) (hb _ hx))
  apply dense_implication
  filter_upwards [ho.eventually_mem hx,hd.continuousAt.eventually_ne he.1,
    (anaWedge (ha _ hx) (hb _ hx)).continuousAt.eventually_ne he.2] with y hy hd hw
  exact frequent_seed ho hy ht hd hw

theorem some_seed (ht : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : RankCase B a b c 3) {p : Point} (hx : p ∈ B) (hm : MovingAt a b c p) :
    ∃ y, ∃ hy : y ∈ B, Conic.Intrinsic (Line.input ho hy ht) := by
  obtain ⟨U,_,hs,hd,hg⟩ := generic_moving ht ho hc hr
  obtain ⟨y,hy,hM⟩ := ((mem_closure_iff_frequently.mp (hd hx)).and_eventually
    (chart_open ht ho hx hm)).exists
  exact ⟨y,hs hy,hg y hy hM (hs hy)⟩

theorem unique (ht : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : RankCase B a b c 3) :
    Generic B (fun x => MovingAt a b c x → ∀ d e f, Triple B d e f μ ν σ →
      Line.Agree 12 a b c d e f x → EqOn d a B ∧ EqOn e b B ∧ EqOn f c B) := by
  apply (generic_moving ht ho hc hr).imp
  intro x hx h hm d e f hs hj
  exact Conic.intrinsic_unique ho hc hx ht hs (h hm hx) hj

end Heat.Helmholtz.Umbilic
