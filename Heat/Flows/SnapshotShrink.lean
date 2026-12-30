module

public import Heat.Flows.SnapshotRegimes
public import Heat.Flows.CyclicSpanning
public import Heat.Flows.LineChart

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {y z : Point} {t s : ℝ}


lemma nearby_arc (ho : IsOpen U) (hp : p ∈ U)
    (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hr : regular a b p) :
    ∀ᶠ y in 𝓝[arc a b B p] p, y ∈ arc a b U p := by
  obtain ⟨σ,hσ,_,_,h⟩ := arc_section ho hp ha.contDiffAt hb.contDiffAt hr
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds h,
    eventually_nhdsWithin_of_eventually_nhds (ho.eventually_mem hp)] with y hy hh hu
  rw [pair_eq_iff.mpr (on_arc hy).2,hσ] at hh
  exact arc_symm hu hh

/-- Shrinking an analytic arc cannot erase variation of the Gram
matrix, even when all the low derivatives at the mark vanish. -/
theorem rank_two_sub (h : RegularArc a b B p) (hr : arcRank a b B p = 2)
    (ho : IsOpen U) (hu : U ⊆ B) (hp : p ∈ U) : arcRank a b U p = 2 := by
  have hx := mem_arc a b h.base
  obtain ⟨⟨y,hy,hne⟩,he⟩ := (rank_two_test hx).mp hr
  apply (rank_two_test (mem_arc a b hp)).mpr
  refine ⟨?_,fun y hy z hz => he y (arc_subset hu hp hy) z (arc_subset hu hp hz)⟩
  by_contra! hs
  have hw := nearby_arc (B := B) ho hp (h.left _ h.base) (h.right _ h.base) (h.reg _ hx)
  apply hne
  funext i
  have ha : AnalyticOnNhd ℝ (fun z => gram a b z i) (arc a b B p) :=
    fun _ hz => anaCoord (h.gram_analytic hz) i
  exact h.continue_eq ha hx (hw.mono fun z hz => congrFun (hs z hz) i) y hy

lemma System.local_pair (h : System B I a b u)
    (ht : t ∈ I) (hs : s ∈ I) (hp : p ∈ B) (hr : regular (u t) (u s) p)
    (hm : ∀ z ∈ B, arcRank a b B z = 2) :
    ∃ U ⊆ B, p ∈ U ∧ Chart U (u t) (u s) ∧
      (∀ z ∈ U, arcRank (u t) (u s) U z = 2) ∧
      basicOnArcs (u t) (u s) U (drift (u t) (u s)) := by
  have ht' := h.analytic _ ht
  have hs' := h.analytic _ hs
  obtain ⟨U,ho,_,hx,hU⟩ := neighborhood_ball
    ((h.dom.eventually_mem hp).and (Cyclic.near (ht' _ hp) (hs' _ hp) hr))
  have sub : U ⊆ B := fun _ hz => (hU _ hz).1
  refine ⟨U,sub,hx,⟨ho,fun _ hz => (ht' _ (sub hz)).contDiffAt,
    fun _ hz => (hs' _ (sub hz)).contDiffAt,fun _ hz => (hU _ hz).2⟩,?_,?_⟩
  · intro z hz
    obtain ⟨_,he,ha⟩ := h.change ht hs (sub hz) (hU _ hz).2
    exact rank_two_sub ha (he.symm.trans (hm _ (sub hz))) ho sub hz
  intro z hz x hx y hy
  have he := (h.change ht hs (sub hz) (hU _ hz).2).1
  have hd : basicOn (arc a b B z) (drift (u t) (u s)) := h.basic_drift ht hs z (sub hz)
  rw [he] at hd
  exact hd x (arc_subset sub hz hx) y (arc_subset sub hz hy)

end Snapshot
end Heat.Flows
