module

public import Heat.Flows.PoleReduction

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


namespace Proportion

open TranslationODE


namespace Nonzero
structure Pair (P : Model K) (a b : K) : Prop extends Equations P where
  eq : P.i = P.j
  valid : P.F ≠ 0
  left : Line P a
  right : Line P b
  law : P.l = a+P.j*b
  zero : P.B₀ a = 0
  one : P.B₁ a b = 0
  two : P.B₂ a b = 0

namespace Pair
variable {P : Model K} {a b : K}
variable [CharZero K] (h : Pair P a b)
include h

omit [CharZero K] in
lemma da : P.δ (P.δ (P.D a)) = 0 := Pole.slope h.toEquations h.left.base h.left.two

omit [CharZero K] in
lemma db : P.δ (P.δ (P.D b)) = 0 := Pole.slope h.toEquations h.right.base h.right.two

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
