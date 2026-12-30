module

public import Heat.Flows.SpectralDegree

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
variable {f g : P} {a b : ℝ} {m n j : ℕ}

variable {v u : Vec} {y z : RealRow} {R : Rows} {p : Labels} {U : Set Labels}
    {K : Pick} {r : Words → Vec} {L : Words → RealRow}

variable {x : RealRow} {A B : RealTable}


def Symbol (r : Words → Vec) :=
  ∃ (L : Words → RealRow) (A B : RealTable), LeadingRows r L ∧ Frozen A B L

/-- The sharp determinant bound requires no passage to a meromorphic
function field. Minimization ranges over all marks and real parameters. -/
theorem some_budget (ho : IsOpen U) (hn : U.Nonempty)
    (hc : ∀ p ∈ U, ClosedAt R p) (hs : ∀ p ∈ U, Symbol (R p)) :
    ∃ p ∈ U, (frame (spanAt R p)).Budget := by
  obtain ⟨K,h,p,hp,t,ht⟩ := pick R hn
  have hz : (pack K (R p)).det ≠ 0 := by
    intro he
    rw [table_det,he,eval_zero] at ht
    contradiction
  obtain ⟨L,A,B,hl,hf⟩ := hs p hp
  obtain ⟨hu,hv⟩ := h.degree_bound hp (h.ranked ho hp (hc p hp) ht) hl hf hz
  exact ⟨p,hp,(frame _).budget_of_det (h.maximal ho hp (hc p hp) hz)
    (in_span K R p) hz hu hv⟩

def Constant (R : Rows) (U : Set Labels) :=
  ∀ p ∈ U, ∀ q ∈ U, ∀ d : P, d ≠ 0 →
    finrank ℝ (Null (spanAt R p) d) = finrank ℝ (Null (spanAt R q) d)

theorem budget (ho : IsOpen U) (hp : p ∈ U) (hc : ∀ q ∈ U, ClosedAt R q)
    (hs : ∀ q ∈ U, Symbol (R q)) (ht : Constant R U) :
    (frame (spanAt R p)).Budget := by
  obtain ⟨q,hq,h⟩ := some_budget ho ⟨p,hp⟩ hc hs
  exact ((frame _).transfer (frame _) (ht p hp q hq)).mpr h

theorem short (ho : IsOpen U) (hp : p ∈ U) (hc : ∀ q ∈ U, ClosedAt R q)
    (hs : ∀ q ∈ U, Symbol (R q)) (ht : Constant R U)
    (hi : RegularPair (spanAt R p) v u) (hn : ¬ScalarPair (spanAt R p) v u) :
    ∃ d : P, d ≠ 0 ∧ d.natDegree ≤ 6 ∧
      ∃ l, Killed (spanAt R p) d l ∧ wronskian v u l ≠ 0 :=
  Frame.select (budget ho hp hc hs ht) hi hn

end Spectral
end Heat.Flows
