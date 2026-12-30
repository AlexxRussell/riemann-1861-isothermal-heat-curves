module

public import Heat.Flows.ShearResultantSecond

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

def u20 (s z : R) :=
  -96*z^2*(60*s^2-144*s+77)

def u11 (s z : R) :=
  -128*z^2*(8*s-15)

def u10 (s z : R) :=
  -12*z*(6*s^4-272*s^3*z-250*s^3+1232*s^2*z+1117*s^2+288*s*z^2-2068*s*z-1545*s-576*z^2+
    1164*z+672)

def u01 (s z : R) :=
  -8*z*(-195*s^3+216*s^2*z+387*s^2-128*s*z-84*s-228*z-108)

def u00 (s z : R) :=
  -3*(-585*s^6+2128*s^5*z+4989*s^5-1536*s^4*z^2-13428*s^4*z-15141*s^4+6056*s^3*z^2+
    29122*s^3*z+21399*s^3+896*s^2*z^3-8196*s^2*z^2-26048*s^2*z-14406*s^2+608*s*z^3+
    4212*s*z^2+7674*s*z+3744*s-2544*z^3-472*z^2+552*z)

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
