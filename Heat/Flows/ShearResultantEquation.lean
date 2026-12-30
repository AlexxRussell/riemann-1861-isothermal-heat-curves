module

public import Heat.Flows.ShearResultantAuxiliary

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

def q0 (s z : R) :=
  p01 s z^2*f00 s z-p01 s z*f01 s z*p00 s z+f02 s z*p00 s z^2

def q1 (s z : R) :=
  p01 s z^2*f10 s z-p01 s z*(f01 s z*p10 s z+f11 s z*p00 s z)+2*f02 s z*p00 s z*p10 s z

def q2 (s z : R) :=
  p01 s z^2*f20 s z-p01 s z*(f01 s z*p20 s z+f11 s z*p10 s z+f21 s z*p00 s z)+
    f02 s z*(p10 s z^2+2*p00 s z*p20 s z)

def q3 (s z : R) :=
  p01 s z^2*f30 s z-p01 s z*(f11 s z*p20 s z+f21 s z*p10 s z)+2*f02 s z*p10 s z*p20 s z

def q4 (s z : R) :=
  -p01 s z*f21 s z*p20 s z+f02 s z*p20 s z^2

def r0 (s z : R) :=
  p01 s z*u00 s z-u01 s z*p00 s z

def r1 (s z : R) :=
  p01 s z*u10 s z-u01 s z*p10 s z-u11 s z*p00 s z

def r2 (s z : R) :=
  p01 s z*u20 s z-u01 s z*p20 s z-u11 s z*p10 s z

def r3 (s z : R) :=
  -u11 s z*p20 s z

def result (s z : R) :=
  res4 (q0 s z) (q1 s z) (q2 s z) (q3 s z) (q4 s z)
    (r0 s z) (r1 s z) (r2 s z) (r3 s z)

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
