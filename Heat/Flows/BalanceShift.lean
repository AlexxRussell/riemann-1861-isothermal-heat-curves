module

public import Heat.Flows.BalanceModel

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

/-- The transverse balance after eliminating the shape and moment.
Only derivatives in the commuting frame occur. -/
def B (l : K) : K :=
  4*P.F^3*(l+1)+P.F^2*(-8*P.j*(l+1)+4*l*P.δ l+2*P.D l+4*P.δ l)+
  P.F*(-24*P.j^2*l^2+4*P.j^2*(l+1)-24*P.j*l*P.δ l-12*P.j*P.D l-
    16*P.j*P.δ l+P.δ (P.D l)-3*P.δ (P.δ l))+
  P.j^2*(-24*l*P.δ l-14*P.D l+12*P.δ l)+
  P.j*(-12*l*P.δ (P.δ l)-12*(P.δ l)^2-11*P.δ (P.D l)+3*P.δ (P.δ l))-
  l*P.δ (P.δ (P.δ l))-3*P.δ l*P.δ (P.δ l)-P.δ (P.δ (P.D l))

end Model

end Proportion
end Shear
end Moving
end Heat.Flows
