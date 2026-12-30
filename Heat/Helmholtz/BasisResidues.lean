module

public import Heat.Helmholtz.BasisLadder

@[expose] public section

/-! One initial dependence for each residue class is enough, irrespective of the order of later relations. -/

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


lemma later (he : m % d = n % d) (hle : m < n) : ∃ k, n = m+d+k*d := by
  have hm := Nat.div_add_mod m d
  have hn := Nat.div_add_mod n d
  have hh : m/d < n/d := by
    by_contra! h
    have ht := Nat.mul_le_mul_left d h
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh
  refine ⟨k,?_⟩
  rw [hk,Nat.mul_add,Nat.mul_succ,Nat.mul_comm d k] at hn
  omega

variable [IsDomain R] [CharZero R]

lemma Orderly.residue (h : Orderly D X d) (U : Ultrafilter Ω) (i : Fin d) :
    ∃ N : ℕ, ∀ᶠ x in U, ∀ n ≥ N, n % d = i.val → Dependent X U n → LinearAt X U n x := by
  by_cases he : ∃ n, n % d = i.val ∧ Dependent X U n
  · obtain ⟨m,hm,h₁⟩ := he
    refine ⟨m+1,?_⟩
    filter_upwards [h.watch h₁] with x hx n hn hi _
    obtain ⟨k,rfl⟩ := later (hm.trans hi.symm) hn
    exact hx k
  exact ⟨0,Eventually.of_forall fun _ n _ hi hn => (he ⟨n,hi,hn⟩).elim⟩

lemma Orderly.tail (h : Orderly D X d) (U : Ultrafilter Ω) :
    ∃ N : ℕ, ∀ᶠ x in U, ∀ n ≥ N, Dependent X U n → LinearAt X U n x := by
  choose N hN using h.residue U
  refine ⟨∑ i, N i,?_⟩
  filter_upwards [eventually_all.mpr hN] with x hx n hn
  let i : Fin d := ⟨n % d,Nat.mod_lt _ h.1⟩
  have hi : N i ≤ ∑ j, N j := Finset.single_le_sum (f:=N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hx i n (hi.trans hn) rfl

theorem Orderly.all (h : Orderly D X d) (U : Ultrafilter Ω) :
    ∀ᶠ x in U, ∀ n, Holds X U n x := by
  obtain ⟨N,hN⟩ := h.tail U
  filter_upwards [finite X U N,hN] with x hx ht
  intro n
  induction n with
  | zero => exact fun f hf => hx f (mono X (Nat.zero_le _) hf)
  | succ n ih =>
    by_cases hn : n < N
    · exact fun f hf => hx f (mono X hn hf)
    by_cases hd : Dependent X U n
    · exact dependent_step ih (ht n (by omega) hd)
    exact independent_step ih hd

end ODEBasis

end Heat.Helmholtz.Rational
