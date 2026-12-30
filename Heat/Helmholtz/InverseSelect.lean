module

public import Heat.Helmholtz.InverseBaire

@[expose] public section

/-! Lift all simple roots satisfying additional polynomial equations at a generic seed to simultaneous identities of complex analytic germs. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


open ScalarJet (Uses test derivativeFamily root_graph complexAt read_complexAt complexAt_uses)
variable {p : Point} {z : ℂ} {g : Point → ℂ} {ι : Type*}
  {F : Point → RingC} {A : Bin p} {H : ι → Point → RingC} {D : ι → Bin p}

def hit (F : Point → RingC) (H : ι → Point → RingC) (y : Point) (z : ℂ) :=
  (F y).eval z = 0 ∧ ∀ i, (H i y).eval z = 0

lemma Tracks.avoids (h : Tracks p F A) (hg : AnalyticAt ℝ g p) :
    ∀ᶠ y in 𝓝 p, (F y).eval (g y) ≠ 0 → ∀ᶠ x in 𝓝 y, (F x).eval (g x) ≠ 0 := by
  have ha : AnalyticAt ℝ (fun y => (F y).eval (g y)) p :=
    (h.analytic (g p)).comp (f := fun y => (y,g y))
      (contDiffAt_id.prodMk hg.contDiffAt).analyticAt
  exact ha.eventually_analyticAt.mono (fun _ hy => hy.continuousAt.eventually_ne)

lemma Tracks.choose [Finite ι] (h : Tracks p F A) (k : ∀ i, Tracks p (H i) (D i))
    (hn : Nearby (hit F H) p) (hz : hit F H p z) (hs : (F p).derivative.eval z ≠ 0) :
    ∃ w : GA p, read p w = z ∧ A.eval w = 0 ∧ ∀ i, (D i).eval w = 0 := by
  obtain ⟨g,hg,hG⟩ := root_graph (h.analytic z) ((F p).hasDerivAt z) hs hz.1
  have he : g p = z := (hG.self_of_nhds hz.1).symm
  have ht : ∀ᶠ y in 𝓝 p, hit F H y (g y) := by
    apply hn.follow hz (hG.mono (fun _ hy ht => hy ht.1))
    filter_upwards [h.avoids hg,eventually_all.mpr (fun i => (k i).avoids hg)] with y hy hi hf
    by_cases hq : (F y).eval (g y) = 0
    · obtain ⟨i,hh⟩ := not_forall.mp (fun h' => hf ⟨hq,h'⟩)
      exact (hi i hh).mono fun _ hx he => hx (he.2 i)
    exact (hy hq).mono fun _ hx he => hx he.1
  refine ⟨complexAt hg,(read_complexAt hg).trans he,
    h.zero (complexAt_uses hg) (ht.mono (fun _ hy => hy.1)),?_⟩
  exact fun i => (k i).zero (complexAt_uses hg) (ht.mono fun _ hy => hy.2 i)

end Heat.Helmholtz.Invertible
