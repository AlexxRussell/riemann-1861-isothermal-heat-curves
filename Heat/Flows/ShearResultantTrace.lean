module

public import Heat.Flows.ShearResultantThird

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

/-- The shape identity and its first two reductions in the normal direction. -/
def F (s z a w : R) :=
  f00 s z+f10 s z*a+f20 s z*a^2+f30 s z*a^3+
    (f01 s z+f11 s z*a+f21 s z*a^2)*w+f02 s z*w^2

def P (s z a w : R) :=
  p00 s z+p10 s z*a+p20 s z*a^2+p01 s z*w

def U (s z a w : R) :=
  u00 s z+u10 s z*a+u20 s z*a^2+(u01 s z+u11 s z*a)*w

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
