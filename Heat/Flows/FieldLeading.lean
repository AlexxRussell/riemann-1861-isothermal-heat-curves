module

public import Heat.Flows.FieldSymbol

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


open Matrix
variable {A B : RealTable} {x y : RealRow} {n : ℕ}
    {U : Set Labels}


def successive (A B : RealTable) (x : RealRow) : Words → RealRow
  | [] => x
  | false :: w => successive A B x w ᵥ* A
  | true :: w => successive A B x w ᵥ* B

lemma principal (ho : IsOpen U) (h : ∀ q ∈ U, Standard T S q)
    (hp : p ∈ U) (hr : Ordinary T S p A B)
    (hx : Leading (point (obstruction T S 3) p) 3 x) :
    LeadingRows (rowField T S p) (successive A B x) := by
  intro w
  induction w generalizing p A B x with
  | nil => exact hx
  | cons b w ih =>
    have hh : ∀ᶠ q in 𝓝 p, ∃ y, Leading (point (extend T S w) q) (3+w.length) y := by
      filter_upwards [ho.eventually_mem hp] with q hq
      obtain ⟨M,N,hm⟩ := h q hq
      obtain ⟨_,y,hy⟩ := hm.consistent ((ho.eventually_mem hq).mono h)
      exact ⟨_,ih hq hm hy⟩
    obtain ⟨V,W,ht,hs⟩ := hr.coeff
    have hv := extend_entries ht hs w
    cases b
    · exact hv.top e₁ hr.horizontal (ih hp hr hx) hh
    exact hv.top e₂ hr.vertical (ih hp hr hx) hh

theorem symbol (ho : IsOpen U) (h : ∀ q ∈ U, Standard T S q) (p) (hp : p ∈ U) :
    Symbol (rowField T S p) := by
  obtain ⟨A,B,hr⟩ := h p hp
  obtain ⟨hc,x,hx⟩ := hr.consistent ((ho.eventually_mem hp).mono h)
  refine ⟨successive A B x,A,B,principal ho h hp hr hx,
    fun _ => rfl,fun _ => rfl,hc,?_⟩
  exact hr.identity hc hx.odd

end Field
end Spectral
end Heat.Flows
