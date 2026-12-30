module

public import Heat.Flows.SnapshotDefinite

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

open FiniteHeat Reduced
variable {T : Set Point}


theorem System.mark_sign (h : System B I a b u) (hr : arcRank a b B p = 2)
    (ht : t ∈ I) (hs : s ∈ I) (l : Local B U a b (u t) (u s) A H W p) (ε : ℝ) :
    p ∈ region a b B ε ↔ 0 < ε * disc (H (pair (u t) (u s) p)) := by
  have hp := l.sub l.mark
  have hreg := l.pencil.chart.reg p l.mark
  have he := (h.change ht hs hp hreg).2.1
  exact (h.toChart.region_change (h.smooth ht) (h.smooth hs) (h.basic _ ht)
    (h.basic _ hs) hp hreg).trans (l.sign (he.symm.trans hr) ε)

theorem System.cyclic (h : System B I a b u) (hi : IsPreconnected I)
    (hp : p ∈ B) (hb : BoundSix a b p) :
    Patch.HasWitness B (arcs B a b) p 6 := by
  obtain ⟨hf,hd⟩ := hb _ h.dom h.conn hp _ Six.Pencil.Fits.arc
  have hu : solves B (arcs B a b) I u := ⟨h.heat,fun _ ht => arcs_iff.mpr (h.basic _ ht)⟩
  obtain ⟨d,hd',hh⟩ := Cyclic.witness h.toChart Subset.rfl
    (fun _ _ _ _ he => he) hp h.dom h.time hi hu (h.spans _ hp)
  exact ⟨d,hd'.trans hd,hh⟩

lemma System.definite_branch (h : System B I a b u) (hm : arcRank a b B p = 2)
    (ht : t ∈ I) (hs : s ∈ I) (l : Local B U a b (u t) (u s) A H W p)
    (hd : p ∈ region a b B 1) (hn : Fiber.variation a b p ≠ 0) :
    let R := remainder A H W 0 (pair (u t) (u s) p)
    (flat R ↔ Flat.InfiniteAt B a b p) ∧
      (Flat.InfiniteAt B a b p ↔ Flat.Rich B a b p) ∧ (¬ flat R ↔ BoundSix a b p) := by
  have he := (h.mark_sign hm ht hs l 1).mp hd
  rw [one_mul] at he
  have hv := (h.variation_change ht hs (l.sub l.mark) (l.pencil.chart.reg _ l.mark)).mp hn
  exact l.definite he (l.pencil.varies l.mark hv)

theorem System.definite_alternative (h : System B I a b u)
    (hm : ∀ z ∈ B, arcRank a b B z = 2) (hd : p ∈ region a b B 1)
    (hn : Fiber.variation a b p ≠ 0) :
    (Flat.Rich B a b p ∨ BoundSix a b p) ∧ ¬ (Flat.Rich B a b p ∧ BoundSix a b p) := by
  obtain ⟨t,ht,s,hs,U,A,H,W,l⟩ := h.analytic_chart hm hd.1
  obtain ⟨hi,hr,hb⟩ := h.definite_branch (hm _ hd.1) ht hs l hd hn
  refine ⟨?_,fun he => he.2.excludes he.1.infinite⟩
  exact (em _).imp (hr.mp ∘ hi.mp) hb.mp

end Snapshot
end Heat.Flows
