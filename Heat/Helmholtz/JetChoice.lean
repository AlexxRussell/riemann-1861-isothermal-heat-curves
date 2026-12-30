module

public import Heat.Helmholtz.JetImplicit

@[expose] public section

/-! Persistent common roots are analytic on a smaller nonempty open set. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {U : Set Point} {x : Point} {F G : Point → RingC} {z : ℂ} {K : Set ℂ}

def test (P : Point → RingC) (t : Point × ℂ) := (P t.1).eval t.2

def smooth (U : Set Point) (P : Point → RingC) : Prop :=
  ∀ x ∈ U, ∀ z, AnalyticAt ℝ (test P) (x,z)

def common (F G : Point → RingC) (x : Point) (z : ℂ) : Prop :=
  (F x).eval z = 0 ∧ (G x).eval z = 0

def simpleAt (F : Point → RingC) (g : Point → ℂ) (x : Point) :=
  AnalyticAt ℝ g x ∧ (F x).derivative.eval (g x) ≠ 0

lemma absent (hf : smooth U F) (hg : smooth U G) (hx : x ∈ U) (he : ¬ common F G x z) :
    ∀ᶠ t in 𝓝 (x,z), ¬ common F G t.1 t.2 := by
  by_cases ht : (F x).eval z = 0
  · have hn : (G x).eval z ≠ 0 := fun hh => he ⟨ht,hh⟩
    exact ((hg x hx z).continuousAt.eventually_ne hn).mono fun _ hy h => hy h.2
  exact ((hf x hx z).continuousAt.eventually_ne ht).mono fun _ hy h => hy h.1

lemma branch_choice (hk : IsCompact K) (ho : IsOpen U)
    (hf : smooth U F) (hg : smooth U G) (hd : smooth U (fun x => (F x).derivative))
    (ha : ∀ y ∈ U, ∃ z ∈ K, common F G y z) (hx : x ∈ U)
    (hr : ∀ z ∈ K, common F G x z → (F x).derivative.eval z ≠ 0) :
    Branch (common F G) (simpleAt F) U := by
  apply persistent hk ho hx ha (fun _ hy _ he => absent hf hg hy he)
  intro z hz he
  have hn := hr z hz he
  obtain ⟨g,hg,hh⟩ := root_graph (hf x hx z) ((F x).hasDerivAt z) hn he.1
  have h₀ : g x = z := (hh.self_of_nhds he.1).symm
  have hm : ∀ᶠ y in 𝓝 x, (F y).derivative.eval (g y) ≠ 0 := by
    have he : ContinuousAt (test (fun x => (F x).derivative)) (x,g x) :=
      (hd x hx _).continuousAt
    have hq : ContinuousAt (fun y => (F y).derivative.eval (g y)) x :=
      he.comp (f := fun y => (y,g y)) (continuousAt_id.prodMk hg.continuousAt)
    exact hq.eventually_ne (by simpa only [h₀] using hn)
  refine ⟨g,?_,hh.mono (fun _ hy ht => hy ht.1)⟩
  filter_upwards [hg.eventually_analyticAt,hm] with y hy ht
  exact ⟨⟨hy,ht⟩,hy.continuousAt⟩

end Heat.Helmholtz.ScalarJet
