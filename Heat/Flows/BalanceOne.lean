module

public import Heat.Flows.BalanceZero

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

def B₁ (a b : K) : K :=
  P.F^2*(-8*a*P.δ b-8*a-8*P.δ a*b-8*P.δ b-8)+
  P.F*(-24*a*P.δ a-6*a*P.δ (P.δ b)-12*P.D a-12*P.δ a*P.δ b-
    16*P.δ a-6*P.δ (P.δ a)*b-3*P.δ (P.D b)-3*P.δ (P.δ b))-
  12*a*P.δ (P.δ a)-a*P.δ (P.δ (P.δ b))-12*(P.δ a)^2-3*P.δ a*P.δ (P.δ b)-
  11*P.δ (P.D a)-3*P.δ (P.δ a)*P.δ b+3*P.δ (P.δ a)-P.δ (P.δ (P.δ a))*b-
  P.δ (P.δ (P.D b))

end Model

end Proportion
end Shear
end Moving
end Heat.Flows
