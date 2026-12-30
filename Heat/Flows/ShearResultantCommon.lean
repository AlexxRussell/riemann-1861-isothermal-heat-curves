module

public import Heat.Flows.ShearResultantEquation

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

set_option maxHeartbeats 1000000 in
lemma common {s z a w : R} (hf : F s z a w = 0) (hp : P s z a w = 0)
    (hu : U s z a w = 0) : result s z = 0 := by
  unfold result
  apply vanish4 (x := a)
  · unfold F at hf
    unfold P at hp
    unfold q0 q1 q2 q3 q4
    linear_combination (p01 s z)^2*hf-
      (p01 s z*(f01 s z+f11 s z*a+f21 s z*a^2)+
        f02 s z*(p01 s z*w-(p00 s z+p10 s z*a+p20 s z*a^2)))*hp
  · unfold U at hu
    unfold P at hp
    unfold r0 r1 r2 r3
    linear_combination p01 s z*hu-(u01 s z+u11 s z*a)*hp

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
