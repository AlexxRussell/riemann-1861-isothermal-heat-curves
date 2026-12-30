module

public import Heat.Flows.ShearResultantCommon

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

variable {T : Type*} [CommRing T]

lemma map_res2 (h : R →+* T) (a b c d e : R) :
    h (res2 a b c d e) = res2 (h a) (h b) (h c) (h d) (h e) := by
  simp only [res2,map_mul,map_sub,map_pow]

lemma map_res3 (h : R →+* T) (a b c d e f g : R) :
    h (res3 a b c d e f g) =
      res3 (h a) (h b) (h c) (h d) (h e) (h f) (h g) := by
  simp only [res3,map_res2,map_mul,map_sub,map_pow]

lemma map_res4 (h : R →+* T) (a b c d e f g i j : R) :
    h (res4 a b c d e f g i j) =
      res4 (h a) (h b) (h c) (h d) (h e) (h f) (h g) (h i) (h j) := by
  simp only [res4,map_res3,map_mul,map_sub,map_pow]

set_option maxHeartbeats 2000000 in
lemma map_result (h : R →+* T) (s z : R) : h (result s z) = result (h s) (h z) := by
  simp only [result,map_res4,q0,q1,q2,q3,q4,r0,r1,r2,r3,
    f30,f21,f20,f11,f10,f02,f01,f00,p20,p10,p01,p00,u20,u11,u10,u01,u00,
    map_add,map_mul,map_neg,map_sub,map_pow,map_ofNat]

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
