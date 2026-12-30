module

public import Heat.Flows.FieldPrincipal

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


lemma high_lower {f : P} {j : ℕ} (h : High f j (n+1) 0) : ∃ a, High f j n a := by
  by_cases hf : f = 0
  · rw [hf]
    exact ⟨_,High.zero j n⟩
  refine ⟨(pad j f).coeff n,?_,rfl⟩
  rw [pad_degree j hf]
  exact Nat.le_of_lt_succ (h.strict hf)

lemma lower {f : Vec} (h : Leading f (n+1) 0) : ∃ x, Leading f n x := by
  choose a ha using fun j => high_lower (n := n) (h j)
  exact ⟨a,ha⟩

lemma zero_lead {x : RealRow} (h : Leading 0 n x) : x = 0 := by
  funext i
  have he := (h i).eq
  simp only [Pi.zero_apply,pad,zero_comp,zero_mul,coeff_zero] at he
  exact he.symm

lemma upper (h : Coeffs p T V) (k : Coeffs p S W)
    (ha : SymbolAt T p A) (hb : SymbolAt S p B)
    (he : ∀ᶠ q in 𝓝 p, ∃ A B, SymbolAt T q A ∧ SymbolAt S q B)
    (i : Fin 4) :
    Leading (point (obstruction T S i) p) (1+wt i+1) ((B*A-A*B) i) := by
  have hm := (k i).top e₁ ha (hb i) (he.mono fun _ hq => by
    obtain ⟨_,_,_,hh⟩ := hq
    exact ⟨_,hh i⟩)
  have hn := (h i).top e₂ hb (ha i) (he.mono fun _ hq => by
    obtain ⟨_,_,hh,_⟩ := hq
    exact ⟨_,hh i⟩)
  have hh : (B*A-A*B) i = B i ᵥ* A - A i ᵥ* B := by
    change (B*A) i - (A*B) i = _
    rw [mul_apply_eq_vecMul,mul_apply_eq_vecMul]
  rw [hh]
  exact leading_sub hm hn

end Field
end Spectral
end Heat.Flows
