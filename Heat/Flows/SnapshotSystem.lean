module

public import Heat.Flows.SnapshotChart

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

/-- A spanning solution on a connected spatial domain. Basicity here
is only required on connected components of fibres. -/
structure System (B : Set Point) (I : Set ℝ) (a b : Scalar) (u : ℝ → Scalar)
    : Prop extends Chart B a b where
  conn : IsPreconnected B
  time : IsOpen I
  heat : ClassicalOn B I u
  basic : ∀ t ∈ I, basicOnArcs a b B (u t)
  spans : ∀ x ∈ B, Spanning u I x

lemma spanning_pair (hs : Spanning u I p) :
    ∃ t ∈ I, ∃ s ∈ I, regular (u t) (u s) p := by
  have hn : ∃ t ∈ I, gradient (u t) p ≠ 0 := by
    by_contra! h
    apply no_span_line (g := ![1,0,0]) (by simp) _ hs
    exact fun s h' => ⟨0,by rw [h s h',zero_smul]⟩
  obtain ⟨t,ht,ht'⟩ := hn
  refine ⟨t,ht,?_⟩
  by_contra! h
  apply no_span_line ht' _ hs
  intro s h'
  exact parallel (not_not.mp (h s h')) ht'

lemma System.analytic (h : System B I a b u) :
    ∀ t ∈ I, AnalyticOnNhd ℝ (u t) B :=
  h.heat.spatial_analytic h.dom h.time

lemma System.smooth (h : System B I a b u) {t : ℝ} (ht : t ∈ I) :
    ∀ x ∈ B, ContDiffAt ℝ 2 (u t) x := fun _ hx => (h.heat.heat t ht _ hx).1

/-- A dense choice of times preserves exactly the same gradient plane. -/
theorem System.dense_times (h : System B I a b u) (hp : p ∈ B) {D : Set ℝ}
    (hd : D ⊆ I) (hc : I ⊆ closure D) :
    Submodule.span ℝ ((fun t => gradient (u t) p) '' D) =
      Submodule.span ℝ ((fun t => gradient (u t) p) '' I) := by
  let X := fun t => gradient (u t) p
  let V := Submodule.span ℝ (X '' D)
  refine le_antisymm (Submodule.span_mono (image_mono hd)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨t,ht,rfl⟩
  have hx : ContinuousAt X t := by
    apply continuousAt_pi.mpr
    intro i
    exact (h.heat.grad t ht p hp i).comp (f := fun s => (s,p)) (x := t) (by fun_prop)
  have hv : IsClosed (V : Set Point) := V.isClosed_of_finiteDimensional
  by_contra hn
  have hh := hx.eventually (hv.isOpen_compl.eventually_mem (show X t ∈ (V : Set Point)ᶜ from hn))
  obtain ⟨s,hs,hs'⟩ := mem_closure_iff_nhds.mp (hc ht) _ hh
  exact hs (Submodule.subset_span (mem_image_of_mem X hs'))

theorem System.sample (h : System B I a b u) (hp : p ∈ B) {D : Set ℝ}
    (hd : D ⊆ I) (hc : I ⊆ closure D) :
    ∃ t ∈ D, ∃ s ∈ D, regular (u t) (u s) p := by
  apply spanning_pair
  rw [Spanning,h.dense_times hp hd hc]
  exact h.spans p hp

variable {t s : ℝ}

theorem System.change (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hr : regular (u t) (u s) p) :
    arc a b B p = arc (u t) (u s) B p ∧ arcRank a b B p = arcRank (u t) (u s) B p ∧
    RegularArc (u t) (u s) B p := by
  obtain ⟨he,hm,hreg⟩ := h.toChart.change (h.smooth ht) (h.smooth hs)
    (h.basic t ht) (h.basic s hs) hp hr
  exact ⟨he,hm,h.dom,hp,h.analytic t ht,h.analytic s hs,hreg⟩


open Classical

/-- A rank test on a single pair of analytic snapshots. The active
pair need only be independent somewhere. -/
theorem System.stratum (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hr : Active B (u t) (u s)) :
    Generic B (fun x => regular (u t) (u s) x ∧
      arcRank a b B x = pairRank B (u t) (u s)) := by
  have hf := h.analytic _ ht
  have hg := h.analytic _ hs
  have aux (x) (hx : x ∈ B) (h₀ : regular (u t) (u s) x)
      (hl : pairRank B (u t) (u s) ≤ arcRank (u t) (u s) B x) :
      regular (u t) (u s) x ∧ arcRank a b B x = pairRank B (u t) (u s) := by
    obtain ⟨_,he,hh⟩ := h.change ht hs hx h₀
    exact ⟨h₀,he.trans (le_antisymm hh.pair_bound hl)⟩
  by_cases hv : HasNonzero B (volume (u t) (u s))
  · apply (generic_nonzero h.dom h.conn (f := volume (u t) (u s))
      (fun _ hx => anaVolume (hf _ hx) (hg _ hx)) hv).imp
    intro x hx hn
    apply aux x hx (first_regular (wedge_first (volume_wedge hn)))
    rw [four_of_volume h.dom hf hg (mem_arc _ _ hx) hn]
    exact (pair_bounds _ _ _).2
  by_cases hw : HasNonzero B (wedge (u t) (u s))
  · apply (generic_nonzero h.dom h.conn (f := wedge (u t) (u s))
      (fun _ hx => anaWedge (hf _ hx) (hg _ hx)) hw).imp
    intro x hx hn
    apply aux x hx (first_regular (wedge_first hn))
    simpa [pairRank,hv,hw] using three_of_wedge h.dom hf hg (mem_arc _ _ hx) hn
  by_cases hd : HasNonzero B (first (u t) (u s))
  · apply (generic_nonzero h.dom h.conn (f := first (u t) (u s))
      (fun _ hx => anaFirst (hf _ hx) (hg _ hx)) hd).imp
    intro x hx hn
    apply aux x hx (first_regular hn)
    simpa [pairRank,hv,hw,hd] using two_of_first h.dom hf hg (mem_arc _ _ hx) hn
  apply (generic_nonzero h.dom h.conn (f := tangent (u t) (u s))
    (fun _ hx => anaTangent (hf _ hx) (hg _ hx)) hr).imp
  intro x hx hn
  apply aux x hx hn
  simp [pairRank,hv,hw,hd,arcRank,rankOn]

theorem System.pair_independent (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hr : Active B (u t) (u s)) {t' s' : ℝ} (ht' : t' ∈ I) (hs' : s' ∈ I)
    (hr' : Active B (u t') (u s')) :
    pairRank B (u t) (u s) = pairRank B (u t') (u s') := by
  obtain ⟨p,hp,hp'⟩ := hr
  obtain ⟨x,_,hx,hy⟩ := ((h.stratum ht hs ⟨p,hp,hp'⟩).and
    (h.stratum ht' hs' hr')).witness ⟨p,hp⟩
  exact hx.2.symm.trans hy.2

/-- Intrinsic generic rank. The maximum on actual connected components
is attained on an open dense set, and every active pair gives it. -/
theorem System.generic (h : System B I a b u) (hn : B.Nonempty) :
    ∃! m : ℕ, 1 ≤ m ∧ m ≤ 4 ∧ IsGreatest (arcRank a b B '' B) m ∧
      Generic B (fun x => arcRank a b B x = m) ∧
      ∀ t ∈ I, ∀ s ∈ I, Active B (u t) (u s) → pairRank B (u t) (u s) = m := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans p hp)
  have ha : Active B (u t) (u s) := ⟨p,hp,hr⟩
  let m := pairRank B (u t) (u s)
  have hg : Generic B (fun x => arcRank a b B x = m) :=
    (h.stratum ht hs ha).imp fun _ _ hx => hx.2
  obtain ⟨y,hy,he⟩ := hg.witness ⟨p,hp⟩
  have hm : IsGreatest (arcRank a b B '' B) m := by
    refine ⟨⟨y,hy,he⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t',ht',s',hs',hr'⟩ := spanning_pair (h.spans x hx)
    obtain ⟨_,hx',hk⟩ := h.change ht' hs' hx hr'
    rw [hx',show m = _ from h.pair_independent ht hs ha ht' hs' ⟨x,hx,hr'⟩]
    exact hk.pair_bound
  exact ⟨m,⟨(pair_bounds _ _ _).1,(pair_bounds _ _ _).2,hm,hg,
    fun _ ht' _ hs' hr' => h.pair_independent ht' hs' hr' ht hs ha⟩,
    fun _ h' => h'.2.2.1.unique hm⟩

end Snapshot
end Heat.Flows
