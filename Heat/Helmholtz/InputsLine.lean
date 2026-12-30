module

public import Heat.Helmholtz.InputsRule

@[expose] public section

/-! The driven line system has open guards only on initial values. -/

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

def initial (y : K → ℝ) (c : Fin n → germs 0) : Base K n → ℝ :=
  Sum.elim y (evaluate 0 ∘ c)

def seed (L : Rule K n) (y : K → ℝ) (c : Fin n → germs 0) : Aux K n → ℝ :=
  Sum.elim (initial y c) (fun q => (applyAt (initial y c) (L.den q.1 q.2))⁻¹)

def Ready (L : Rule K n) (l : Fin 3) (y : K → ℝ) (c : Fin n → germs 0) :=
  (∀ b, Univariate l (c b)) ∧ ∀ i j, applyAt (initial y c) (L.den i j) ≠ 0

abbrev core (j : K) : Aux K n := .inl (.inl j)
abbrev control (K : Type) (b : Fin n) : Aux K n := .inl (.inr b)

structure Lift (L : Rule K n) (l : Fin 3) (y : K → ℝ) (c : Fin n → germs 0)
    (Y : Aux K n → germs 0) : Prop where
  line : ∀ k, Univariate l (Y k)
  start : ∀ j, evaluate 0 (Y (core j)) = y j
  reads : ∀ b, Y (control K b) = c b
  inverse : ∀ i j, applyAt (Y ∘ Sum.inl) (L.den i j) * Y (.inr (i,j)) = 1
  deriv : ∀ j, (ringAt 0).D l (Y (core j)) =
    Y (.inr (l,j)) * applyAt (Y ∘ Sum.inl) (L.num l j)

lemma Lift.at_start (h : Lift L l y c Y) :
    evaluate 0 ∘ (Y ∘ Sum.inl) = initial y c := by
  funext a
  rcases a with j|b
  · exact h.start j
  exact congrArg (evaluate 0) (h.reads b)

lemma Lift.den (h : Lift L l y c Y) (i j) :
    applyAt (initial y c) (L.den i j) * evaluate 0 (Y (.inr (i,j))) = 1 := by
  have he := congrArg (evaluate 0) (h.inverse i j)
  rw [map_mul,map_applyAt,h.at_start,map_one] at he
  exact he

lemma Lift.ready (h : Lift L l y c Y) : Ready L l y c := by
  constructor
  · intro b
    rw [←h.reads]
    exact h.line _
  exact fun i j => left_ne_zero_of_mul_eq_one (h.den i j)

end Parametric

end Heat.Helmholtz.Rational
