module

public import Heat.Flows.FieldTrace
public import Heat.Flows.FieldUpper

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


structure Ordinary (T S : PolyMatrix) (p : Labels) (A B : RealTable) : Prop where
  coeff : ∃ V W, Coeffs p T V ∧ Coeffs p S W
  horizontal : SymbolAt T p A
  vertical : SymbolAt S p B
  exactRows : ∀ i : Fin 4, i ≠ 3 → point (obstruction T S i) p = 0
  free : (A*A) 0 3 ≠ 0 ∨ (A*B) 0 3 ≠ 0
  left : A 0 = axis 1
  right : B 0 = axis 2
  trace : ∃ a b : ℝ, a • A 1 + b • A 2 = axis 0

def Standard (T S : PolyMatrix) (p : Labels) := ∃ A B, Ordinary T S p A B

lemma Ordinary.closed (h : Ordinary T S p A B) : ClosedAt (rowField T S) p := by
  obtain ⟨_,_,ht,hs⟩ := h.coeff
  exact Field.closed ht hs

lemma Ordinary.consistent (h : Ordinary T S p A B) (he : ∀ᶠ q in 𝓝 p, Standard T S q) :
    A * B = B * A ∧ ∃ x, Leading (point (obstruction T S 3) p) 3 x := by
  obtain ⟨_,_,ht,hs⟩ := h.coeff
  have hc := upper ht hs h.horizontal h.vertical (he.mono fun _ hq => by
    obtain ⟨C,D,H⟩ := hq
    exact ⟨C,D,H.horizontal,H.vertical⟩)
  have hx (i) (hi : i ≠ 3) : (B*A-A*B) i = 0 := by
    have hh := hc i
    rw [h.exactRows _ hi] at hh
    exact zero_lead hh
  have hk := commute hx ((hc 3).even) h.free
  have h₃ := hc 3
  rw [hk,sub_self] at h₃
  exact ⟨hk,lower (n := 3) h₃⟩

end Field
end Spectral
end Heat.Flows
