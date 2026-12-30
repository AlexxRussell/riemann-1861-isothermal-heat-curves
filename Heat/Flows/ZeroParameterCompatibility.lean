module

public import Heat.Flows.ZeroParameterVariation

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
/-- Coefficients of the mixed equation after the transverse and
radial equations have been used. -/
def e₂ (a b : K) := -2560*a^3*(2*b-1)/441

def e₃ (a b d v t : K) :=
  -a*(3136*a^2*d+3840*a*b^2-432*a*b-1176*a*v-744*a+1323*t)/588

def e₄ (a b d v t : K) :=
  -(7104*a^2*b*d-1984*a^2*d-8400*a*b^2-4200*a*b*v+8568*a*b+1512*a*v-
    2184*a-147*b*t+735*t)/196

def e₅ (a b d v t : K) :=
  -(448*a^2*d^2-192*a*b^2*d-880*a*b*d-504*a*d*v+824*a*d+112*b^3+
    56*b^2*v-56*b^2+280*b*v-112*b+63*d*t+126*v^2-280*v+56)/28

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
