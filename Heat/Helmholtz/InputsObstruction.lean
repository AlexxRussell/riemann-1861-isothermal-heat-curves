module

public import Heat.Helmholtz.InputsCut

@[expose] public section

/-! A finite set of possible simple obstructions for each polynomial identity. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type*} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
variable {A : Type} [CommRing A] [NeZero n] {b : Fin n → K}
  {P : Poly (Index K n)} {T : Index K n → A} {j : Fin n × ℕ} {u : (Fin n × ℕ) → ℤ}

open Fibre (shifted_change)
structure Test (K : Type) (n : ℕ) where
  order : ℕ
  side : Fin n
  poly : Poly (Prefix K n order)

def Test.slope (e : Test K n) : Poly (Prefix K n e.order) :=
  pderiv (tip _ e.side) e.poly

def Simple (T : Index K n → A) (e : Test K n) :=
  applyAt (start e.order T) e.poly = 0 ∧ applyAt (start e.order T) e.slope ≠ 0

def choices (P : Poly (Index K n)) (w : (Fin n × ℕ) → ℤ) (N : ℕ) :
    Finset (Test K n) := by
  classical
  exact (Finset.range N).biUnion fun k =>
    let S := Fibre.shift (tip _ (pick n k).1) (crop P w k)
    (Finset.range S.natDegree).image fun j => ⟨k/n,(pick n k).1,S.coeff j⟩

lemma choices_cover [IsDomain A] [CharZero A] (h : applyAt T P = 0) {w : (Fin n × ℕ) → ℤ} {N : ℕ}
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
  obtain ⟨j,hn,h₁,h₂⟩ := shifted_change hp hz
  let e : Test K n := ⟨k/n,(pick n k).1,(Fibre.shift (tip _ (pick n k).1) (crop P w k)).coeff j⟩
  refine ⟨e,?_,h₁,h₂⟩
  rw [choices]
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hn,rfl⟩⟩

end Parametric

end Heat.Helmholtz.Rational
