module

public import Heat.Flows.ShearResultantFirst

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

def p20 (s z : R) :=
  384*z^2*(2*s-3)

def p10 (s z : R) :=
  24*z*(-15*s^3+8*s^2*z+90*s^2-72*s*z-144*s+76*z+69)

def p01 (s z : R) :=
  8*z*(20*s-33)*(-3*s+4*z+3)

def p00 (s z : R) :=
  3*(-117*s^5+532*s^4*z+1101*s^4-512*s^3*z^2-3684*s^3*z-3579*s^3+2344*s^2*z^2+8672*s^2*z+
    5331*s^2+448*s*z^3-3376*s*z^2-8484*s*z-3744*s-768*z^3+1576*z^2+2964*z+1008)

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
