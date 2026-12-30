module

public import Heat.Flows.ShearTransferRoot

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

lemma exceptional [CharZero L] (hr : P.Regular) {u : L} (hu : u^2 = M.i P.H⁻¹)
    (hz : P.frame.B ≠ 0)
    (he : leading P.frame = 0 ∧ middle P.frame = 0 ∧ last P.frame = 0) :
    Exceptional.Hyp (V).frame u := by
  have h := M.regular hr
  exact ⟨⟨h.basic,h.curvature,h.basic.no_drift h.curvature⟩,
    by rw [M.B]; exact M.nz hz,
    h.scales.ro,h.scales.do',h.brackets,M.root_scale hr hu,
    by rw [M.valueLeading,he.1,map_zero],
    by rw [M.valueMiddle,he.2.1,map_zero],
    by rw [M.valueLast,he.2.2,map_zero]⟩

end Extension

end Shear
end Moving
end Heat.Flows
