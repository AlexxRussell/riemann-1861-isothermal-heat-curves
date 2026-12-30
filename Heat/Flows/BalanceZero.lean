module

public import Heat.Flows.BalanceIndependent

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

def B₀ (a : K) : K :=
  P.F^3*(4*a+4)+P.F^2*(4*a*P.δ a+2*P.D a+4*P.δ a)+P.F*(P.δ (P.D a)-3*P.δ (P.δ a))-
  a*P.δ (P.δ (P.δ a))-3*P.δ a*P.δ (P.δ a)-P.δ (P.δ (P.D a))

end Model

end Proportion
end Shear
end Moving
end Heat.Flows
