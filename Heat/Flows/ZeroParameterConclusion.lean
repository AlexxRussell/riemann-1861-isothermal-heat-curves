module

public import Heat.Flows.ZeroParameterStable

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


namespace Vanishing
variable {P : Model K} {X Y Z a b c d f g x y z : K}

/-- At F = 0 the normalized cubic still has zero discriminant.
No order or positivity assumption is needed for this algebraic step. -/
theorem classification [CharZero K] (h : Equations P) (hi : P.i = P.j) (hf : P.F = 0) :
    Nonzero.disc P.x P.L P.U = 0 := by
  obtain ⟨a,b,d,p⟩ := profile h hi hf
  by_cases ha : a = 0
  · exact p.stable h ha
  exact p.moving h ha

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
