module

public import Heat.Flows.ShearResultantCoefficients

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
lemma specialized [CharZero R] :
    result (0 : R) 1 ≠ 0 := by
  have hi : result (0 : ℤ) 1 ≠ 0 := by
    norm_num [result,q0,q1,q2,q3,q4,r0,r1,r2,r3,
      f30,f21,f20,f11,f10,f02,f01,f00,p20,p10,p01,p00,u20,u11,u10,u01,u00,res4,res3,res2]
  have he := map_result (Int.castRingHom R) 0 1
  rw [map_zero,map_one] at he
  rw [←he]
  exact Int.cast_ne_zero.mpr hi

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
