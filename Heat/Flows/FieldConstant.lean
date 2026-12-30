module

public import Heat.Flows.FieldNull

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}

open Reduced.Flat
variable {r s : PolyRow} {a b : GermRow p} {T : PolyMatrix} {V : GermTable p}


variable {S : PolyMatrix} {W : GermTable p}


open scoped ContDiff
open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E →L[ℝ] E}



open Frobenius
variable {d : P} {J K : Segment}


def OnBox (T S : PolyMatrix) (J K : Segment) : Prop :=
  ∀ r ∈ J.whole, ∀ s ∈ K.whole, Standard T S (place r s)

lemma OnBox.inside (h : OnBox T S J K) (p) (hp : p ∈ box J K) : Standard T S p := by
  have he := h (p 0) (J.inner_subset hp.1) (p 1) (K.inner_subset hp.2)
  rwa [place_coords] at he

theorem OnBox.constant (h : OnBox T S J K) : Constant (rowField T S) (box J K) := by
  intro p hp q hq d hd
  let _ := Spectral.finite hd
  let e := (Module.finBasis ℝ (Residue d)).equivFun
  let Z := LinearMap.toContinuousLinearMap (e.conj (action d Polynomial.X))
  have he (x) : e ((Polynomial.X : P) • x) = Z (e x) := by
    change _ = e (action d Polynomial.X (e.symm (e x)))
    rw [e.symm_apply_apply,action_eq]
  obtain ⟨L⟩ := Frobenius.transfer
    (fun r hr s hs => constrained (h r hr s hs) Z) hp hq
  let f (p : Labels) := (identify e).ofSubmodules _ _ (identify_admissible he T S p)
  exact ((f p).symm.trans (L.trans (f q))).finrank_eq

theorem OnBox.budget (h : OnBox T S J K) (hp : p ∈ box J K) :
    (frame (spanAt (rowField T S) p)).Budget := by
  apply Spectral.budget (box_open J K) hp _ (symbol (box_open J K) h.inside) h.constant
  intro q hq
  obtain ⟨_,_,hr⟩ := h.inside q hq
  exact hr.closed

end Field
end Spectral
end Heat.Flows
