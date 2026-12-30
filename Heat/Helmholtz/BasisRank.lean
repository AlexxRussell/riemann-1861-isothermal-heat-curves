module

public import Heat.Helmholtz.BasisResidues

@[expose] public section

/-! Order derivatives first by number of differentiations and then by component. The extra dummy component also handles the empty alphabet. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ODEBasis
open Polynomial
variable {R Ω K : Type*} [CommRing R]
  {X : ℕ → Ω → R} {U : Ultrafilter Ω} {f g : Ω → R} {m n d : ℕ}

variable {S : Subring (Ω → R)} {P Q : Polynomial (Ω → R)}

variable {D : Derivative R}


def derivatives (D : Derivative R) (Y : K → R) (j : K × ℕ) := D.act^[j.2] (Y j.1)

def family (D : Derivative R) (Y : Ω → K → R) (j : K × ℕ) (x : Ω) :=
  derivatives D (Y x) j

def rank (D : Derivative R) (Y : Ω → K → R) (hd : 0 < d) (e : Option K ≃ Fin d)
    (n : ℕ) (x : Ω) :=
  D.act^[n/d] ((e.symm ⟨n%d,Nat.mod_lt _ hd⟩).elim 0 (Y x))

lemma rank_step (D : Derivative R) (Y : Ω → K → R) (hd : 0 < d)
    (e : Option K ≃ Fin d) : Orderly D (rank D Y hd e) d := by
  refine ⟨hd,fun n => ?_⟩
  funext x
  have he : (⟨(n+d)%d,Nat.mod_lt _ hd⟩ : Fin d) = ⟨n%d,Nat.mod_lt _ hd⟩ :=
    Fin.ext (Nat.add_mod_right n d)
  rw [step,rank,rank,he,Nat.add_div_right _ hd,Function.iterate_succ_apply']

lemma rank_at (D : Derivative R) (Y : Ω → K → R) (hd : 0 < d)
    (e : Option K ≃ Fin d) (j : K × ℕ) :
    ∃ n, rank D Y hd e n = family D Y j := by
  let i := e (some j.1)
  refine ⟨i.val + j.2*d,?_⟩
  funext x
  have he : (⟨(i.val+j.2*d)%d,Nat.mod_lt _ hd⟩ : Fin d) = i := by
    apply Fin.ext
    change (i.val+j.2*d)%d = i.val
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt]
  rw [rank,he,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt i.isLt,Nat.zero_add]
  dsimp only [i]
  rw [Equiv.symm_apply_apply]
  rfl

lemma enumeration [Fintype K] (D : Derivative R) (Y : Ω → K → R) :
    ∃ X d, Orderly D X d ∧ ∀ j, ∃ n, X n = family D Y j := by
  let e := Fintype.equivFin (Option K)
  have hd : 0 < Fintype.card (Option K) := Fintype.card_pos
  exact ⟨_,_,rank_step D Y hd e,rank_at D Y hd e⟩

end ODEBasis

end Heat.Helmholtz.Rational
