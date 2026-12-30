module

public import Heat.Flows.ShearScalingNormal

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

namespace Geometry
namespace Gauge
variable {S : Frame K} {x w α r : K} [CharZero K] (h : Gauge S x w α r)
include h

local notation "P" => (scale S w α r)

omit [CharZero K] in
lemma ht (y : K) : (P).H ((P).T y) = (P).T ((P).H y)+(2*(P).a-(P).v)*(P).T y := by
  change w*S.R (Geometry.side S y) =
    Geometry.side S (w*S.R y)+(2*(w*S.x)-w*S.A)*Geometry.side S y
  have hi := h.brackets.rt y
  rw [Frame.α,h.toData.w,Frame.γ] at hi
  rw [h.lprod,lateral,lateral,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.factor]
  linear_combination w*(-2/S.h)*hi

lemma db :
    S.D S.β = S.T S.x+S.h*S.β-2*S.x*S.V-2*S.β*(S.F-S.Y) := by
  rw [h.curvature.db,Frame.α,Frame.γ,h.toData.w,map_add,map_add,Moving.half,h.basic.tA,
    mul_zero,map_zero]
  ring

lemma tb :
    S.T S.β = S.D S.A/2-S.D S.x-S.h*(S.A/2-S.x)-
      2*S.x*(S.F-S.Y)+2*S.β*S.V := by
  rw [h.curvature.tb,Frame.α,Frame.γ,h.toData.w,map_sub,Moving.half]
  ring

end Gauge

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
