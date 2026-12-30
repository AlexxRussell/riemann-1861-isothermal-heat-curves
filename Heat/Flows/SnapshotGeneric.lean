module

public import Heat.Flows.SnapshotStationary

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


/-- Persistent proportionality forces every basic heat to be
stationary on an open patch, contradicting the spanning condition. -/
theorem Local.nonzero (l : Local B U a b f g A H W p)
    (h : System B I a b u) (hi : IsPreconnected I) :
    HasNonzero U (Fiber.variation f g) := by
  have ha := l.pencil.chart.first
  have hb := l.pencil.chart.second
  have ho := l.pencil.chart.dom
  have he : ∃ z ∈ U, first f g z ≠ 0 := by
    by_contra! hz
    have h₁ := (l.pencil.regular_arc l.mark).rank_one fun y hy => hz y (on_arc hy).1
    have h₂ := l.pencil.rank_two l.mark
    omega
  obtain ⟨z,hz,hn⟩ := he
  by_contra hv
  apply h.stationary_contradiction hi (l.sub hz)
  filter_upwards [ho.eventually_mem hz,
    (anaFirst (ha z hz) (hb z hz)).continuousAt.eventually_ne hn] with w hw hn'
  intro t ht
  exact l.pencil.stationary hw hn' ((ho.eventually_mem hw).mono (zero_on hv))
    (h.analytic t ht _ (l.sub hw)) (l.transfer.basic l.sub (h.basic t ht))
    (l.transfer.basic l.sub (h.basic_lap ht))

theorem Local.generic (l : Local B U a b f g A H W p)
    (h : System B I a b u) (hi : IsPreconnected I) :
    Generic U (fun z => Fiber.variation f g z ≠ 0 ∧
      ¬ ∃ k : ℝ, gram f g z = k • H (pair f g z)) := by
  have hv : AnalyticOnNhd ℝ (Fiber.variation f g) U := by
    intro z hz
    have ha := l.pencil.chart.first z hz
    have hb := l.pencil.chart.second z hz
    exact anaCross (anaGram ha hb) (anaFirst ha hb)
  exact (generic_nonzero l.pencil.chart.dom l.conn hv (l.nonzero h hi)).imp
    fun _ hz he => ⟨he,l.pencil.varies hz he⟩

theorem System.nonproportional (h : System B I a b u) (hi : IsPreconnected I)
    (hm : ∀ z ∈ B, arcRank a b B z = 2) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hr : regular (u t) (u s) p) :
    Generic B (fun z => Fiber.variation (u t) (u s) z ≠ 0) := by
  obtain ⟨U,A,H,W,l⟩ := h.pencil hm ht hs hp hr
  obtain ⟨z,hz,hn⟩ := l.nonzero h hi
  apply generic_nonzero h.dom h.conn _ ⟨z,l.sub hz,hn⟩
  intro y hy
  have ha := h.analytic t ht y hy
  have hb := h.analytic s hs y hy
  exact anaCross (anaGram ha hb) (anaFirst ha hb)

end Snapshot
end Heat.Flows
