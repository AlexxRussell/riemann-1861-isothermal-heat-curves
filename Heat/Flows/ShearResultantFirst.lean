module

public import Heat.Flows.ShearResultantQuartic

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


namespace Exceptional

namespace Geometry.Obstruction
variable {R : Type*} [CommRing R]

def f30 (s z : R) :=
  -192*z*(4*s-7)

def f21 (_s z : R) :=
  128*z

def f20 (s z : R) :=
  24*(-19*s^3+40*s^2*z+91*s^2-128*s*z-132*s+96*z+60)

def f11 (s z : R) :=
  -48*(-5*s^2+8*s*z+13*s-12*z-8)

def f10 (s z : R) :=
  -48*z*(4*s-7)*(-3*s+4*z+3)

def f02 (s z : R) :=
  16*(-3*s+4*z+3)

def f01 (s z : R) :=
  32*z*(-3*s+4*z+3)

def f00 (s z : R) :=
  3*(39*s^4-152*s^3*z-270*s^3+128*s^2*z^2+752*s^2*z+591*s^2-448*s*z^2-1080*s*z-528*s+
    336*z^2+480*z+168)

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
