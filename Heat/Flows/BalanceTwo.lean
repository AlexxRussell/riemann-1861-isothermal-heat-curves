module

public import Heat.Flows.BalanceOne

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

namespace Model
variable (P : Model K)

def B₂ (a b : K) : K :=
  -24*P.F^3*b^2+P.F^2*(-48*a*b-44*b*P.δ b)+
  P.F*(-24*a^2-36*a*P.δ b+4*a-36*P.δ a*b-12*b*P.δ (P.δ b)-24*P.D b-
    12*(P.δ b)^2+8*P.δ b+4)-
  24*a*P.δ a-6*a*P.δ (P.δ b)-14*P.D a-12*P.δ a*P.δ b+12*P.δ a-
  6*P.δ (P.δ a)*b-b*P.δ (P.δ (P.δ b))-3*P.δ b*P.δ (P.δ b)-7*P.δ (P.D b)+
    3*P.δ (P.δ b)

end Model

end Proportion
end Shear
end Moving
end Heat.Flows
