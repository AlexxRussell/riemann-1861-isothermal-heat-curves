module

public import Heat.Flows.ZeroParameterReduce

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
/-- Components in the reciprocal-speed coordinate. The letters v and
t stand for the first and second horizontal derivatives of d. -/
def line (j a b d : K) := a+j*b+j^2*d
def shape (j a b d : K) := (a-j*(b+1)-3*d*j^2)/2
def moment (j a b d v : K) :=
  -a^2/12-j*a*(19*b-13)/14-j^2*(6*a*d-b^2-3*v+1)/4-j^3*d*(b+1)/2-3*d^2*j^4/4
def flux (j a b d v : K) :=
  a^2/3+j*a*(8*b-11)/14-j^2*v/4-j^3*d/2-j^4*d^2
def source (j a b d v t : K) :=
  -2*a^3/9-2*j*a^2*(5*b-27)/49-
  j^2*(56*a^2*d+96*a*b^2-228*a*b-42*a*v+132*a-21*t)/28+
  j^3*(48*a*b*d+32*a*d-14*b^2-7*b*v-49*v+14)/14+
  3*j^4*d*(4*a*d+2*b-3*v+2)/2+6*j^5*d^2*(b+1)+6*j^6*d^3

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
