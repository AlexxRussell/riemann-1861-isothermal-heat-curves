module

public import Heat.Flows.SnapshotTransfer

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {y z : Point} {t s : ℝ}

variable {A H : Labels → Point} {W : Labels → Labels} {E : Point → Point → Prop}


theorem System.pencil (h : System B I a b u) (hm : ∀ z ∈ B, arcRank a b B z = 2)
    (ht : t ∈ I) (hs : s ∈ I) (hp : p ∈ B) (hr : regular (u t) (u s) p) :
    ∃ U A H W, Local B U a b (u t) (u s) A H W p := by
  obtain ⟨T,hT,hp',hc,hr',hd⟩ := h.local_pair ht hs hp hr hm
  obtain ⟨y,hy,hne⟩ := ((rank_two_test (mem_arc _ _ hp')).mp (hr' p hp')).1
  obtain ⟨U,hs',hx,_,A,H,W,hq,ha,hh⟩ := hc.pencil (fun _ hz => h.analytic t ht _ (hT hz))
    (fun _ hz => h.analytic s hs _ (hT hz)) hr' hd hp' hy hne
  obtain ⟨V,hv,htr⟩ := h.transfer ht hs hp hT hc.reg
  obtain ⟨S,ho,hc',hp'',hS⟩ := neighborhood_ball
    ((hq.chart.dom.eventually_mem hx).and (show ∀ᶠ z in 𝓝 p, z ∈ V from hv))
  have hsub : S ⊆ U := fun _ hz => (hS _ hz).1
  have hh' : S ⊆ T ∩ V := fun _ hz => ⟨hs' (hsub hz),(hS _ hz).2⟩
  exact ⟨S,A,H,W,(hsub.trans hs').trans hT,hc',hp'',hq.shrink ho hsub,
    fun _ hz => htr _ (hz.trans hh'),ha,y,arc_subset hT hp' hy,hh⟩

/-- Every mark has analytic coordinates supplied by two actual
snapshots. The original labels need only be twice differentiable. -/
theorem System.analytic_chart (h : System B I a b u) (hm : ∀ z ∈ B, arcRank a b B z = 2)
    (hp : p ∈ B) : ∃ t ∈ I, ∃ s ∈ I, ∃ U A H W, Local B U a b (u t) (u s) A H W p := by
  obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans _ hp)
  exact ⟨t,ht,s,hs,h.pencil hm ht hs hp hr⟩

lemma Local.sign (h : Local B U a b f g A H W p)
    (hr : arcRank f g B p = 2) (ε : ℝ) :
    p ∈ region f g B ε ↔ 0 < ε * disc (H (pair f g p)) := by
  obtain ⟨z,hz,he⟩ := h.secant
  have hp := h.sub h.mark
  refine ⟨?_,fun hd => ⟨hp,z,hz,by rwa [he] at hd⟩⟩
  rintro ⟨_,y,hy,hd⟩
  have hn := h.pencil.ne _ h.mark
  rw [he] at hn ⊢
  obtain ⟨_,hc⟩ := (rank_two_test (mem_arc f g hp)).mp hr
  obtain ⟨r,hr⟩ := parallel (hc z hz y hy) hn
  rw [hr,disc_smul,mul_left_comm] at hd
  exact pos_of_mul_pos_right hd (sq_nonneg _)

end Snapshot
end Heat.Flows
