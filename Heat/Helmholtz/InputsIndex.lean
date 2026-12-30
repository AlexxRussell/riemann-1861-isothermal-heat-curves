module

public import Heat.Helmholtz.InputsPull

@[expose] public section

/-! All entries in an extended state are axial derivatives of the original state. -/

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
variable {Ω : Type} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {Ω' Ω'' : Type} {ρ : Ω' → Ω}

def position (b : Fin n → K) (m : ℕ) : Prefix K n m → K × ℕ :=
  Sum.elim (fun j => (j,0)) (fun j => (b j.2,j.1.val+1))

lemma extent_data (a : K → Batch p) (l : Fin 3) (b : Fin n → K) (m : ℕ) :
    extent a l b m = data l a ∘ position b m := by
  funext j
  rcases j with j|⟨j,r⟩
  · rfl
  exact (Function.iterate_succ_apply (d l) j.val (a (b r))).symm

lemma pull_extent (ρ : Ω' → Ω) (a : K → Batch p) (l : Fin 3) (b : Fin n → K) (m : ℕ) :
    extent (pull p ρ ∘ a) l b m = pull p ρ ∘ extent a l b m := by
  rw [extent_data,extent_data,pull_data]
  rfl

def further (b : Fin n → K) (m : ℕ) (j : Prefix K n m × ℕ) : K × ℕ :=
  ((position b m j.1).1,j.2 + (position b m j.1).2)

lemma data_extent (a : K → Batch p) (l : Fin 3) (b : Fin n → K) (m : ℕ) :
    data l (extent a l b m) = data l a ∘ further b m := by
  rw [extent_data]
  funext ⟨j,k⟩
  exact (Function.iterate_add_apply (d l) k (position b m j).2 (a (position b m j).1)).symm

def indexPoly (g : I → J) : Poly I →+* Poly J :=
  applyAt (MvPolynomial.X ∘ g)

lemma indexPoly_eval (s : J → Batch p) (g : I → J) (q : Poly I) :
    applyAt s (indexPoly g q) = applyAt (s ∘ g) q := by
  rw [indexPoly,map_applyAt]
  simp only [Function.comp_def,applyAt_X]

end Parametric

end Heat.Helmholtz.Rational
