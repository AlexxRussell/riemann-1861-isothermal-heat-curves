module

public import Heat.Helmholtz.DrivenPush

@[expose] public section

/-! A rational system on the line driven by two scalar analytic functions. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Drive
open Null (germs)
open Line (evaluate)
open Ray (Univariate Plane Slab Aux Rule)
open Realize (ringAt)
variable {K : Type} {L : Rule K} {l : Fin 3} {y : K → ℝ}
  {c : Bool → germs 0} {Y Z : Aux K → germs 0}


abbrev Input := Bool × Bool

def forcing (l : Fin 3) (c : Bool → germs 0) : Input → germs 0
  | (b,false) => (ringAt 0).D l (c b)
  | (b,true) => (ringAt 0).D l ((ringAt 0).D l (c b))

def initial (l : Fin 3) (y : K → ℝ) (c : Bool → germs 0) : Slab K → ℝ :=
  Sum.elim (Sum.elim y (evaluate 0 ∘ c)) (fun b => evaluate 0 ((ringAt 0).D l (c b)))

def seed (L : Rule K) (l : Fin 3) (y : K → ℝ) (c : Bool → germs 0) : Aux K → ℝ :=
  Sum.elim (initial l y c) (fun q => (applyAt (initial l y c) (L.den q.1 q.2))⁻¹)

def Ready (L : Rule K) (l : Fin 3) (y : K → ℝ) (c : Bool → germs 0) :=
  (∀ b, Univariate l (c b)) ∧ ∀ i j, applyAt (initial l y c) (L.den i j) ≠ 0

abbrev core (j : K) : Aux K := .inl (.inl (.inl j))
abbrev control (K : Type) (b : Bool) : Aux K := .inl (.inl (.inr b))
abbrev speed (K : Type) (b : Bool) : Aux K := .inl (.inr b)

structure Lift (L : Rule K) (l : Fin 3) (y : K → ℝ) (c : Bool → germs 0)
    (Y : Aux K → germs 0) : Prop where
  line : ∀ k, Univariate l (Y k)
  start : ∀ j, evaluate 0 (Y (core j)) = y j
  reads : ∀ b, Y (control K b) = c b
  moves : ∀ b, Y (speed K b) = (ringAt 0).D l (c b)
  inverse : ∀ i j, applyAt (Y ∘ Sum.inl) (L.den i j) * Y (.inr (i,j)) = 1
  deriv : ∀ j, (ringAt 0).D l (Y (core j)) =
    Y (.inr (l,.inl j)) * applyAt (Y ∘ Sum.inl) (L.num l (.inl j))

lemma Lift.at_start (h : Lift L l y c Y) :
    evaluate 0 ∘ (Y ∘ Sum.inl) = initial l y c := by
  funext a
  rcases a with (j|b)|b
  · exact h.start j
  · exact congrArg (evaluate 0) (h.reads b)
  exact congrArg (evaluate 0) (h.moves b)

lemma Lift.den (h : Lift L l y c Y) (i j) :
    applyAt (initial l y c) (L.den i j) * evaluate 0 (Y (.inr (i,j))) = 1 := by
  have he := congrArg (evaluate 0) (h.inverse i j)
  rw [map_mul,map_applyAt,h.at_start,map_one] at he
  exact he

lemma Lift.ready (h : Lift L l y c Y) : Ready L l y c := by
  constructor
  · intro b
    rw [←h.reads]
    exact h.line _
  exact fun i j => left_ne_zero_of_mul_eq_one (h.den i j)

end Drive

end Heat.Helmholtz.Rational
