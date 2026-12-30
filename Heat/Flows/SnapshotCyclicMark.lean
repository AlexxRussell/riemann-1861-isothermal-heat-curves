module

public import Heat.Flows.TiltChart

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


namespace Tilt

variable {r : ℝ} {q : Labels}

lemma witness (h : System B I a b u) (hi : IsPreconnected I)
    (l : Local B U a b f g A H W p)
    (he : ¬ ∃ r : ℝ, gram f g p = r • H (pair f g p)) :
    Marked B a b p := by
  obtain ⟨r,hr⟩ := nonzero (l.pencil.ne _ l.mark)
  have hp := mem_image_of_mem (pair f g) l.mark
  have ch := l.pencil.chart
  apply Spectral.Field.Connection.Jet.marked (chart ch r) l.mark l.sub h hi
    (transfer l.transfer r) (analytic_symbol r (l.pencil.base _ hp))
    (analytic_symbol r (l.pencil.line _ hp)) (analytic_rates r (l.pencil.drift _ hp))
    analyticAt_const
  · rw [symbol_pair]
    exact hr
  rintro ⟨c,hc⟩
  rw [change_gram r (ch.first p l.mark) (ch.second p l.mark),symbol_pair,← map_smul] at hc
  exact he ⟨c,gramAction_inj (units r) hc⟩

end Tilt

/-- A nonproportional Gram matrix on the connected arc through the
mark suffices in every signature, including at a parabolic point. -/
theorem System.cyclic_mark (h : System B I a b u) (hi : IsPreconnected I)
    (hm : ∀ z ∈ B, arcRank a b B z = 2) (hp : p ∈ B) (hn : Distinct a b B p) :
    Marked B a b p := by
  obtain ⟨t,ht,s,hs,U,A,H,W,l⟩ := h.analytic_chart hm hp
  exact Tilt.witness h hi l ((h.distinct (hm p hp) ht hs l).mp hn)

/-- Every indefinite mark admits a real cyclic heat column of
length two to six. Its first two entries are independent at the
prescribed mark and its exponential spans on every open time interval. -/
theorem System.indefinite_mark (h : System B I a b u) (hi : IsPreconnected I)
    (hm : ∀ z ∈ B, arcRank a b B z = 2) (hd : p ∈ region a b B (-1)) :
    Marked B a b p :=
  h.cyclic_mark hi hm hd.1 (h.indefinite_distinct hm hd)

end Snapshot
end Heat.Flows
