module

public import Heat.Helmholtz.InverseSlope
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

/-! Every invertible graph chart contains arbitrarily close valid seeds. At each seed the graph slopes are determined to the same order as the spatial data. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open Bivariate (step step_analytic step_second)
variable {p : Point} {a b c : Scalar} {F : Labels → ℝ}
  {B : Set Point} {μ ν σ : ℝ} {G : Fin 3 → germs p}


variable {d e f : Scalar} {n : ℕ}

lemma ana_detH {y : Labels} (hf : AnalyticAt ℝ F y) : AnalyticAt ℝ (Null.detH F) y := by
  have H (u v : Labels) : AnalyticAt ℝ (fun t => Hess F t u v) y := by
    apply (step_analytic (step_analytic hf v) u).congr
    exact hf.eventually_analyticAt.mono fun _ ht => step_second u v ht
  exact ((H e₁ e₁).mul (H e₂ e₂)).sub ((H e₁ e₂).pow 2)

theorem frequent_valid (ho : IsOpen B) (hc : IsPreconnected B) (hx : p ∈ B)
    (ht : Triple B a b c μ ν σ) (hr : RankCase B a b c 3)
    (hf : AnalyticAt ℝ F (pair a b p)) (hg : c =ᶠ[𝓝 p] F ∘ pair a b)
    (hi : Null.detH F (pair a b p) ≠ 0) :
    ∃ᶠ y in 𝓝 p, ∃ hy : y ∈ B, ∃ s : Sheet (input ho hy ht), Valid s ∧
      s.det = Null.detH F (pair a b y) := by
  obtain ⟨U,hu,hs,hd,he⟩ := Symbol.deviation_nonzero ho hc ht hr
  have hp := (Null.ana_pair (Reg.eigen_analytic ho ht.first _ hx)
    (Reg.eigen_analytic ho ht.second _ hx)).continuousAt
  have hq := (hp.eventually hf.eventually_analyticAt).and
    ((eventually_eventually_nhds.mpr hg).and (hp.eventually ((ana_detH hf).continuousAt.eventually_ne hi)))
  have H : Dense {x | Ready a b F x} := dense_of_mem_residual (ready a b F)
  intro hn
  obtain ⟨x,hx,hw⟩ := ((mem_closure_iff_frequently.mp (hd hx)).and_eventually
    (eventually_eventually_nhds.mpr (hq.and hn))).exists
  obtain ⟨y,hy,hu',⟨hf,hg,hi⟩,hn⟩ := ((mem_closure_iff_frequently.mp (H x)).and_eventually
    ((hu.eventually_mem hx).and hw)).exists
  exact hn ⟨hs hu',valid_graph ho (hs hu') ht (he _ hu') hf hg hi hy⟩

theorem comparison (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ)
    (hu : Triple B d e f μ ν σ) (hn : 12 ≤ n) (hj : Agree n a b c d e f p) :
    let H := input ho hx hu - input ho hx ht
    Layer n H ∧ Tests (n+1) (Conic.roots (input ho hx ht)) (pairing (n+1) H) := by
  have hh := (agree_iff ho hx ht hu).mp hj
  have hz := actual ho hx ht hu hn hj
  rw [←map_sub] at hz
  exact ⟨⟨fun i => ((input_wave ho hx hu i).sub (input_wave ho hx ht i)).trace (hh i),
    hh⟩,(mem_space.mp hz).1⟩

theorem slopes (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ)
    (hu : Triple B d e f μ ν σ) (hn : 12 ≤ n) (hj : Agree n a b c d e f p)
    (s : Sheet (input ho hx ht)) (t : Sheet (input ho hx hu)) (hs : Valid s) :
    t.m - s.m ∈ vanish p n ∧ t.l - s.l ∈ vanish p n := by
  obtain ⟨hh,hv⟩ := comparison ho hx ht hu hn hj
  exact hs.slopes t hn hh hv

end Heat.Helmholtz.Invertible
