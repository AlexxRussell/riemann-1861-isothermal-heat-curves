module

public import Heat.Flows.FieldClosure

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


def SymbolAt (T : PolyMatrix) (p : Labels) (A : RealTable) :=
  ∀ i, Leading (point (T i) p) (1+wt i) (A i)

lemma Entries.top (h : Entries p r a) (v : Labels)
    (ht : SymbolAt T p A) (hl : Leading (point r p) n x)
    (he : ∀ᶠ q in 𝓝 p, ∃ y, Leading (point r q) n y) :
    Leading (point (move v T r) p) (n+1) (x ᵥ* A) := by
  intro j
  have hc := (h j).high (n := n) (j := wt j) v (he.mono fun q hq => by
    obtain ⟨y,hy⟩ := hq
    exact ⟨y j,hy j⟩)
  have hh (i) := High.mul (m := 1) (hl i) (ht i j)
  have hz := hc.add (High.sum Finset.univ hh)
  rw [zero_add] at hz
  simp only [point,move,Pi.add_apply,Finset.sum_apply,Pi.mul_apply]
  exact hz

lemma leading_neg (h : Leading (point r p) n x) : Leading (point (-r) p) n (-x) :=
  fun j => (h j).neg

lemma leading_sub (h : Leading (point r p) n x) (k : Leading (point s p) n y) :
    Leading (point (r-s) p) n (x-y) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact fun j => (h j).add ((leading_neg k) j)

end Field
end Spectral
end Heat.Flows
