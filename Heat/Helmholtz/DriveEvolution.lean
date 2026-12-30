module

public import Heat.Helmholtz.DriveLine

@[expose] public section

/-! Polynomial evolution on the enlarged state, including the inverses of all denominators. -/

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

abbrev State (K : Type) := Aux K ⊕ Input

def raw (K : Type) (a : Slab K) : Poly (State K) := MvPolynomial.X (.inl (.inl a))
def reciprocal (i : Fin 3) (j : Plane K) : Poly (State K) :=
  MvPolynomial.X (.inl (.inr (i,j)))

def rate (L : Rule K) (l : Fin 3) : Slab K → Poly (State K)
  | .inl (.inl j) => reciprocal l (.inl j) * applyAt (raw K) (L.num l (.inl j))
  | .inl (.inr b) => MvPolynomial.X (.inr (b,false))
  | .inr b => MvPolynomial.X (.inr (b,true))

def evolution (L : Rule K) (l : Fin 3) : Aux K → Poly (State K) :=
  Sum.elim (rate L l) (fun a =>
    -(reciprocal a.1 a.2 * reciprocal a.1 a.2 * Driven.push (raw K) (rate L l) (L.den a.1 a.2)))

abbrev full (l : Fin 3) (c : Bool → germs 0) (Y : Aux K → germs 0) : State K → germs 0 :=
  Sum.elim Y (forcing l c)

lemma raw_of (l : Fin 3) (c : Bool → germs 0) (Y : Aux K → germs 0) :
    applyAt (full l c Y) ∘ raw K = Y ∘ Sum.inl :=
  funext fun a => applyAt_X (full l c Y) (.inl (.inl a))

lemma rate_core (L : Rule K) (l : Fin 3) (c : Bool → germs 0) (Y : Aux K → germs 0) (j : K) :
    applyAt (full l c Y) (rate L l (.inl (.inl j))) =
      Y (.inr (l,.inl j)) * applyAt (Y ∘ Sum.inl) (L.num l (.inl j)) := by
  rw [rate,map_mul,map_applyAt,raw_of,reciprocal,applyAt_X]
  rfl

def Rates (L : Rule K) (l : Fin 3) (c : Bool → germs 0) (Y : Aux K → germs 0) :=
  ∀ a : Slab K, (ringAt 0).D l (Y (.inl a)) = applyAt (full l c Y) (rate L l a)

lemma Rates.inv (h : Rates L l c Y) (i j) :
    applyAt (full l c Y) (evolution L l (.inr (i,j))) =
      -(Y (.inr (i,j)) * Y (.inr (i,j)) * (ringAt 0).D l (applyAt (Y ∘ Sum.inl) (L.den i j))) := by
  have he := Driven.push_apply (raw K) (rate L l) (L.den i j)
    (Y ∘ Sum.inl) (full l c Y) (fun a => congrFun (raw_of l c Y).symm a) h
  rw [he]
  simp only [evolution,Sum.elim_inr,map_neg,map_mul,reciprocal,applyAt_X,full,Sum.elim_inl]

end Drive

end Heat.Helmholtz.Rational
