module

public import Heat.Helmholtz.InverseGlobal

@[expose] public section

/-! Simple incidence on an analytic family. Each simple root persists on a full neighbourhood of its seed. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open ScalarJet (test liftRoot derivativeFamily)
variable {p : Point} {z : ℂ} {g : Point → ℂ}
  {F : Point → RingC} {A : Bin p} {ι : Type*} {H : ι → Point → RingC}


def simple (F : Point → RingC) (x : Point) :=
  {z | (F x).eval z = 0 ∧ (F x).derivative.eval z ≠ 0}

lemma finite_simple (F : Point → RingC) (p : Point) : (simple F p).Finite := by
  by_cases hn : F p = 0
  · simp [simple,hn]
  exact (finite_setOfPred_isRoot hn).subset fun _ h => h.1

lemma Tracks.follow (h : Tracks p F A) (hg : AnalyticAt ℝ g p) :
    AnalyticAt ℝ (fun y => (F y).eval (g y)) p :=
  (h.analytic (g p)).comp (f := fun y => (y,g y))
    (contDiffAt_id.prodMk hg.contDiffAt).analyticAt

lemma Tracks.simple_graph (h : Tracks p F A) (hz : z ∈ simple F p) :
    ∃ g : Point → ℂ, g p = z ∧ AnalyticAt ℝ g p ∧ (∀ᶠ y in 𝓝 p, g y ∈ simple F y) ∧
      ∀ᶠ t in 𝓝 (p,z), (F t.1).eval t.2 = 0 → t.2 = g t.1 := by
  obtain ⟨L,hL⟩ := ScalarJet.invertible_root (h.analytic z) ((F p).hasDerivAt z) hz.2
  have ht : ContDiffAt ℝ ω (liftRoot (test F)) (p,z) :=
    contDiffAt_fst.prodMk (h.analytic z).contDiffAt
  let f := ht.localInverse hL (by decide)
  let e := fun y : Point => (y,(0:ℂ))
  have he : e p = liftRoot (test F) (p,z) := Prod.ext rfl hz.1.symm
  have hm : ContDiffAt ℝ ω f (e p) := by
    rw [he]
    exact ht.to_localInverse hL (by decide)
  let g := fun y => (f (e y)).2
  have ha : AnalyticAt ℝ g p :=
    (hm.comp p (contDiffAt_id.prodMk contDiffAt_const)).snd.analyticAt
  have h₁ : ∀ᶠ t in 𝓝 (p,z), f (liftRoot (test F) t) = t :=
    (ht.hasStrictFDerivAt hL (by decide)).eventually_left_inverse
  have hg : g p = z := by
    unfold g
    rw [he,h₁.self_of_nhds]
  refine ⟨g,hg,ha,?_,?_⟩
  · have h₂ : ∀ᶠ t in 𝓝 (e p), liftRoot (test F) (f t) = t := by
      rw [he]
      exact (ht.hasStrictFDerivAt hL (by decide)).eventually_right_inverse
    have hc : ContinuousAt e p := continuousAt_id.prodMk_nhds continuousAt_const
    have hd : (derivativeFamily F p).eval (g p) ≠ 0 := by rw [hg]; exact hz.2
    filter_upwards [hc.eventually h₂,(h.deriv.follow ha).continuousAt.eventually_ne hd]
      with y hy hD
    have hx : (f (e y)).1 = y := congrArg Prod.fst hy
    have hs : (F (f (e y)).1).eval (g y) = 0 := congrArg Prod.snd hy
    rw [hx] at hs
    exact ⟨hs,hD⟩
  filter_upwards [h₁] with t ht he
  have hh : liftRoot (test F) t = e t.1 := Prod.ext rfl he
  rw [hh] at ht
  exact congrArg Prod.snd ht.symm

end Heat.Helmholtz.Invertible
