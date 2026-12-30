module

public import Heat.Helmholtz.RayPairRealize
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

/-! A finite differential basis for ordinary analytic lines. Use an orderly ranking of the derivative variables and the prime of ultrafilter identities. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ODEBasis
open Polynomial
variable {R Ω K : Type*} [CommRing R]
  {X : ℕ → Ω → R} {U : Ultrafilter Ω} {f g : Ω → R} {m n d : ℕ}


def Low (X : ℕ → Ω → R) (n : ℕ) : Subring (Ω → R) :=
  (applyAt (fun j : Fin n => X j.val)).range

lemma coord (X : ℕ → Ω → R) (hn : m < n) : X m ∈ Low X n :=
  ⟨MvPolynomial.X (⟨m,hn⟩ : Fin n),applyAt_X _ _⟩

lemma induct_low {P : (Ω → R) → Prop} (h : f ∈ Low X n)
    (hint : ∀ j : ℤ, P (j : Ω → R))
    (hvar : ∀ i < n, P (X i))
    (hadd : ∀ a b, P a → P b → P (a+b))
    (hmul : ∀ a b, P a → P b → P (a*b)) : P f := by
  obtain ⟨q,rfl⟩ := h
  induction q using MvPolynomial.induction_on with
  | C j => rw [applyAt_C];exact hint j
  | add A B ih jh => rw [map_add];exact hadd _ _ ih jh
  | mul_X A j ih => rw [map_mul,applyAt_X];exact hmul _ _ ih (hvar _ j.isLt)

lemma mono (X : ℕ → Ω → R) (he : m ≤ n) : Low X m ≤ Low X n := by
  intro f h
  exact induct_low (P:=fun a => a ∈ Low X n) h (intCast_mem _)
    (fun i hi => coord _ (hi.trans_le he))
    (fun _ _ => (Low X n).add_mem) (fun _ _ => (Low X n).mul_mem)

abbrev Vanishes (U : Ultrafilter Ω) (f : Ω → R) := ∀ᶠ x in U, f x = 0

lemma away (h : ¬ Vanishes U f) : ∀ᶠ x in U, f x ≠ 0 := Ultrafilter.eventually_not.mpr h

def Holds (X : ℕ → Ω → R) (U : Ultrafilter Ω) (n : ℕ) (x : Ω) :=
  ∀ f ∈ Low X n, Vanishes U f → f x = 0

def identities (Y : K → Ω → R) (U : Ultrafilter Ω) : Ideal (Poly K) where
  carrier := {q | Vanishes U (applyAt Y q)}
  add_mem' := by
    intro p q hp hq
    change Vanishes U (applyAt Y p) at hp
    change Vanishes U (applyAt Y q) at hq
    change Vanishes U (applyAt Y (p+q))
    exact (hp.and hq).mono fun x h => by rw [map_add,Pi.add_apply,h.1,h.2,add_zero]
  zero_mem' := by
    change Vanishes U (applyAt Y 0)
    rw [map_zero]
    exact Eventually.of_forall fun _ => rfl
  smul_mem' := by
    intro p q hq
    change Vanishes U (applyAt Y q) at hq
    change Vanishes U (applyAt Y (p*q))
    exact hq.mono fun x h => by rw [map_mul,Pi.mul_apply,h,mul_zero]

end ODEBasis

end Heat.Helmholtz.Rational
