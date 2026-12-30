module

public import Heat.Flows.SnapshotDistinct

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


def Marked (B : Set Point) (a b : Scalar) (p : Point) :=
  ∃ T ⊆ B, IsOpen T ∧ IsPreconnected T ∧ p ∈ T ∧ Patch.HasWitness T (arcs T a b) p 6

lemma System.marked (h : System B I a b u) (hi : IsPreconnected I) (hp : p ∈ B)
    (ha : Flat.Rich B a b p ∨ BoundSix a b p) : Marked B a b p := by
  rcases ha with ⟨U,hs,ho,hp',hr⟩|hb
  · obtain ⟨T,ht,hc,hx,hT⟩ := neighborhood_ball (ho.eventually_mem hp')
    have sub : T ⊆ U := fun _ hz => hT _ hz
    obtain ⟨H,hw⟩ := (hr T sub ht hc hx _ Six.Pencil.Fits.arc).2.1
    exact ⟨T,sub.trans hs,ht,hc,hx,2,by decide,Flat.roots,by decide,H,hw⟩
  exact ⟨B,Subset.rfl,h.dom,h.conn,hp,h.cyclic hi hp hb⟩

theorem System.distinct (h : System B I a b u) (hr : arcRank a b B p = 2)
    (ht : t ∈ I) (hs : s ∈ I) (l : Local B U a b (u t) (u s) A H W p) :
    Distinct a b B p ↔ ¬ ∃ k : ℝ, gram (u t) (u s) p = k • H (pair (u t) (u s) p) := by
  have hp := l.sub l.mark
  have hreg := l.pencil.chart.reg p l.mark
  have he := (h.change ht hs hp hreg).2.1
  exact (h.toChart.distinct_change (h.smooth ht) (h.smooth hs) (h.basic _ ht)
    (h.basic _ hs) hp hreg).trans (l.direction (he.symm.trans hr))

/-- At every definite mark sharing its connected fibre arc with a
nonproportional symbol there is a cyclic witness of length at most six.
This includes marks where the tangential derivative vanishes. -/
theorem System.definite_mark (h : System B I a b u) (hi : IsPreconnected I)
    (hm : ∀ z ∈ B, arcRank a b B z = 2) (hd : p ∈ region a b B 1)
    (hn : Distinct a b B p) :
    Marked B a b p ∧ (Flat.Rich B a b p ∨ BoundSix a b p) ∧
      (Flat.InfiniteAt B a b p ↔ ¬ BoundSix a b p) := by
  obtain ⟨t,ht,s,hs,U,A,H,W,l⟩ := h.analytic_chart hm hd.1
  have he := (h.mark_sign (hm p hd.1) ht hs l 1).mp hd
  rw [one_mul] at he
  obtain ⟨hf,hr,hb⟩ := l.definite he ((h.distinct (hm p hd.1) ht hs l).mp hn)
  have ha := (em _).imp (hr.mp ∘ hf.mp) hb.mp
  exact ⟨h.marked hi hd.1 ha,ha,by rw [← hf,← hb,not_not]⟩

theorem System.indefinite_distinct (h : System B I a b u)
    (hm : ∀ z ∈ B, arcRank a b B z = 2) (hd : p ∈ region a b B (-1)) :
    Distinct a b B p := by
  obtain ⟨t,ht,s,hs,U,A,H,W,l⟩ := h.analytic_chart hm hd.1
  apply (h.distinct (hm p hd.1) ht hs l).mpr
  have he := (h.mark_sign (hm p hd.1) ht hs l (-1)).mp hd
  simp only [disc,neg_one_mul,neg_pos,sub_neg] at he
  exact Flat.nonproportional (l.pencil.chart.reg p l.mark) he.le

end Snapshot
end Heat.Flows
