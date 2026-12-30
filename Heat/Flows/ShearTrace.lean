module

public import Heat.Flows.ShearShape

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


variable {S : Frame K}

namespace Shear
variable [CharZero K]

def W (S : Frame K) := S.x*S.Y+S.β*S.V

variable (H : Data S)
include H

lemma Data.trace :
    4*S.z*W S =
      (S.h*S.A-S.D S.A-S.R S.Q+(4*S.Q-2*S.h)*S.x)*S.z
        -S.R S.P-S.A*S.P+2*S.x*S.P := by
  have hj := Basic.jac H.curvature
  rw [H.w,map_zero,add_zero,Basic.tb' H.curvature,H.w,add_zero] at hj
  unfold W
  linear_combination S.z*hj - H.side + 4*S.x*H.basic.zF

end Shear
end Moving
end Heat.Flows
