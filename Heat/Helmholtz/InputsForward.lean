module

public import Heat.Helmholtz.InputsEvolution

@[expose] public section

/-! Consistency of the driven polynomial ODE gives uniqueness of the axial lift. -/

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

lemma Lift.rates (h : Lift L l y c Y) : Rates L l c Y := by
  rintro (j|b)
  · rw [rate_core]
    exact h.deriv j
  rw [rate,applyAt_X]
  exact congrArg ((ringAt 0).D l) (h.reads b)

abbrev Follows (L : Rule K n) (l : Fin 3) (y : K → ℝ) (c : Fin n → germs 0)
    (Y : Aux K n → germs 0) :=
  Driven.Solves (evolution L l) l (seed L y c) (forcing l c) Y

lemma Lift.follows (h : Lift L l y c Y) : Follows L l y c Y := by
  refine ⟨?_,h.line,?_⟩
  · rintro (a|⟨i,j⟩)
    · exact congrFun h.at_start a
    exact eq_inv_of_mul_eq_one_right (h.den i j)
  rintro (a|⟨i,j⟩)
  · exact h.rates a
  exact (Drive.d_inverse (h.inverse i j) l).trans (h.rates.inv i j).symm

lemma forcing_line (hc : ∀ b, Univariate l (c b)) : ∀ j, Univariate l (forcing l c j) :=
  fun j => (hc j).next

theorem Lift.unique (h : Lift L l y c Y) (k : Lift L l y c Z) : Y = Z :=
  h.follows.unique k.follows (forcing_line h.ready.1)

end Parametric

end Heat.Helmholtz.Rational
