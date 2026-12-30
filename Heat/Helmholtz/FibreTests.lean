module

public import Heat.Helmholtz.FibreCut

@[expose] public section

/-! Each polynomial obstruction gives a finite list of possible simple constraints on promoted control coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

open Ray (Records Rule Aux Plane Slab auxiliary prolong couple)
open Drive (core control speed Lift)
variable {K : Type} {L : Rule K} {a : K → Batch p} {r : Bool → Batch p}
  {y : K → ℝ} {c : Bool → germs 0} {Y : Aux K → germs 0} {o : Point}

variable {P : Poly (Index K)} {w : Labels → ℤ}

variable {A : Type*} [CommRing A] {T : Index K → A} {j : Labels} {k : ℕ}

open MvPolynomial (pderiv)

structure Test (K : Type) where
  order : ℕ
  side : Bool
  poly : Poly (Prefix K order)

def Test.slope (e : Test K) : Poly (Prefix K e.order) :=
  pderiv (tip _ e.side) e.poly

def Simple (T : Index K → A) (e : Test K) :=
  applyAt (start e.order T) e.poly = 0 ∧ applyAt (start e.order T) e.slope ≠ 0

def choices (P : Poly (Index K)) (w : Labels → ℤ) (N : ℕ) :
    Finset (Test K) := by
  classical
  exact (Finset.range N).biUnion fun k =>
    let S := shift (tip _ (pick k).1) (crop P w k)
    (Finset.range S.natDegree).image fun n => ⟨k/2,(pick k).1,S.coeff n⟩

lemma choices_cover [IsDomain A] [CharZero A] (h : applyAt T P = 0) {N : ℕ}
    (hu : applyAt (mixed T w N) P = applyAt T P)
    (hw : applyAt (T ∘ Sum.inr) (specialize w P) ≠ 0) :
    ∃ e ∈ choices P w N, Simple T e := by
  classical
  rw [specialize_eval,←mixed_zero] at hw
  have he : ∃ j, applyAt (mixed T w j) P = 0 := ⟨N,hu.trans h⟩
  have hp := Nat.find_spec he
  have ht := Nat.find_min' he (hu.trans h)
  have hn : Nat.find he ≠ 0 := fun h => hw (h ▸ hp)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hz := Nat.find_min he (show k < Nat.find he by omega)
  rw [hk,←crop_eval] at hp
  rw [←crop_update] at hz
  obtain ⟨n,hn,h₁,h₂⟩ := shifted_change hp hz
  let e : Test K := ⟨k/2,(pick k).1,(shift (tip _ (pick k).1) (crop P w k)).coeff n⟩
  refine ⟨e,?_,h₁,h₂⟩
  rw [choices]
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hn,rfl⟩⟩

end Fibre

end Heat.Helmholtz.Rational
