module

public import Heat.Helmholtz.DriveEvolution

@[expose] public section

/-! Every true line lift follows the polynomial evolution with the prescribed initial vector. -/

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


lemma Lift.rates (h : Lift L l y c Y) : Rates L l c Y := by
  rintro ((j|b)|b)
  · rw [rate_core]
    exact h.deriv j
  · rw [rate,applyAt_X]
    exact congrArg ((ringAt 0).D l) (h.reads b)
  rw [rate,applyAt_X]
  exact congrArg ((ringAt 0).D l) (h.moves b)

lemma d_inverse {r t : germs 0} (h : r*t = 1) (l : Fin 3) :
    (ringAt 0).D l t = -(t*t*(ringAt 0).D l r) := by
  have hd := congrArg ((ringAt 0).D l) h
  rw [Realize.Space.mul,Driven.D_one] at hd
  linear_combination t*hd - (ringAt 0).D l t*h

abbrev Follows (L : Rule K) (l : Fin 3) (y : K → ℝ) (c : Bool → germs 0)
    (Y : Aux K → germs 0) :=
  Driven.Solves (evolution L l) l (seed L l y c) (forcing l c) Y

lemma Lift.follows (h : Lift L l y c Y) : Follows L l y c Y := by
  refine ⟨?_,h.line,?_⟩
  · rintro (a|⟨i,j⟩)
    · exact congrFun h.at_start a
    exact eq_inv_of_mul_eq_one_right (h.den i j)
  rintro (a|⟨i,j⟩)
  · exact h.rates a
  exact (d_inverse (h.inverse i j) l).trans (h.rates.inv i j).symm

lemma forcing_line (hc : ∀ b, Univariate l (c b)) : ∀ j, Univariate l (forcing l c j) := by
  rintro ⟨b,(_|_)⟩
  · exact (hc b).next
  exact (hc b).next.next

theorem Lift.unique (h : Lift L l y c Y) (k : Lift L l y c Z) : Y = Z :=
  h.follows.unique k.follows (forcing_line h.ready.1)

end Drive

end Heat.Helmholtz.Rational
