module

public import Heat.Helmholtz.InputsLine

@[expose] public section

/-! The axial equations become a polynomial ODE with the first derivatives of the prescribed inputs as forcing. -/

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

variable {L : Rule K n} {b : Fin n → K} {y : K → ℝ}
  {c : Fin n → germs 0} {Y Z : Aux K n → germs 0}

def forcing (l : Fin 3) (c : Fin n → germs 0) := (ringAt 0).D l ∘ c

abbrev State (K : Type) (n : ℕ) := Aux K n ⊕ Fin n

def raw (K : Type) (a : Base K n) : Poly (State K n) := MvPolynomial.X (.inl (.inl a))
def reciprocal (i : Fin 3) (j : K) : Poly (State K n) :=
  MvPolynomial.X (.inl (.inr (i,j)))

def rate (L : Rule K n) (l : Fin 3) : Base K n → Poly (State K n)
  | .inl j => reciprocal l j * applyAt (raw K) (L.num l j)
  | .inr b => MvPolynomial.X (.inr b)

def evolution (L : Rule K n) (l : Fin 3) : Aux K n → Poly (State K n) :=
  Sum.elim (rate L l) (fun a =>
    -(reciprocal a.1 a.2 * reciprocal a.1 a.2 * Driven.push (raw K) (rate L l) (L.den a.1 a.2)))

abbrev full (l : Fin 3) (c : Fin n → germs 0) (Y : Aux K n → germs 0) : State K n → germs 0 :=
  Sum.elim Y (forcing l c)

lemma raw_of (l : Fin 3) (c : Fin n → germs 0) (Y : Aux K n → germs 0) :
    applyAt (full l c Y) ∘ raw K = Y ∘ Sum.inl :=
  funext fun a => applyAt_X (full l c Y) (.inl (.inl a))

lemma rate_core (L : Rule K n) (l : Fin 3) (c : Fin n → germs 0) (Y : Aux K n → germs 0) (j : K) :
    applyAt (full l c Y) (rate L l (.inl j)) =
      Y (.inr (l,j)) * applyAt (Y ∘ Sum.inl) (L.num l j) := by
  rw [rate,map_mul,map_applyAt,raw_of,reciprocal,applyAt_X]
  rfl

def Rates (L : Rule K n) (l : Fin 3) (c : Fin n → germs 0) (Y : Aux K n → germs 0) :=
  ∀ a : Base K n, (ringAt 0).D l (Y (.inl a)) = applyAt (full l c Y) (rate L l a)

lemma Rates.inv (h : Rates L l c Y) (i j) :
    applyAt (full l c Y) (evolution L l (.inr (i,j))) =
      -(Y (.inr (i,j)) * Y (.inr (i,j)) * (ringAt 0).D l (applyAt (Y ∘ Sum.inl) (L.den i j))) := by
  have he := Driven.push_apply (raw K) (rate L l) (L.den i j)
    (Y ∘ Sum.inl) (full l c Y) (fun a => congrFun (raw_of l c Y).symm a) h
  rw [he]
  simp only [evolution,Sum.elim_inr,map_neg,map_mul,reciprocal,applyAt_X,full,Sum.elim_inl]

end Parametric

end Heat.Helmholtz.Rational
