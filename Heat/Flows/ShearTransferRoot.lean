module

public import Heat.Flows.ShearTransferLinear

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

namespace Extension
variable {L : Type*} [Field L] {P : Patch K} {W : Space L}
  (M : Extension P.P W)
local notation "V" => extendPatch P M

lemma root_scale (hr : P.Regular) {u : L} (hu : u^2 = M.i P.H⁻¹) :
    (V).frame.O*u^4 = 1 := by
  rw [M.frameO,show u^4 = (u^2)^2 by ring,hu,← map_pow,← map_mul]
  change M.i (P.H^2 * (P.H⁻¹)^2) = 1
  rw [inv_pow,mul_inv_cancel₀ (show P.H^2 ≠ 0 from hr.nzO),map_one]

end Extension

end Shear
end Moving
end Heat.Flows
