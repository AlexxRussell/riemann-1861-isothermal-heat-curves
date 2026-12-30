module

public import Heat.Flows.ShearResultantTrace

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

def shape (s z a w : R) :=
  -8*a*w+15*s^2-24*s*z-39*s+36*z+24

def normal (s z a w : R) :=
  4*a^2-6*a*s+8*a-3*s+2*w+6*z+3

def slope (s z a w : R) :=
  48*a^2*z-24*a*s^3+48*a*s^2*z+114*a*s^2+24*a*s*w-120*a*s*z-162*a*s-24*a*w+72*a*z+72*a-
    45*s^3-24*s^2*w+30*s^2*z+162*s^2+32*s*w*z+48*s*w+48*s*z^2-78*s*z-189*s-32*w*z-24*w-
    72*z^2+48*z+72

def tangent (s z a w : R) :=
  96*a*s*z-168*a*z+57*s^3-120*s^2*z-273*s^2+384*s*z+396*s-8*w^2-16*w*z-288*z-180

def mult (s z a : R) :=
  8*(6*a*s-4*a*z-6*a-15*s^2+20*s*z+33*s-24*z-18)

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
