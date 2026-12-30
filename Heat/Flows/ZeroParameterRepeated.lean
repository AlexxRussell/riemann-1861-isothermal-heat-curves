module

public import Heat.Flows.ZeroParameterMoving
public import Heat.Flows.DoubleConclusion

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
namespace Profile
variable {P : Model K} {a b d : K}
variable [CharZero K] (p : Profile P a b d) (h : Equations P)
include p h

lemma moving (ha : a ≠ 0) : Nonzero.disc P.x P.L P.U = 0 := by
  obtain ⟨hl,hu⟩ := p.triple h ha
  rw [hl,hu,Nonzero.disc]
  ring

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
