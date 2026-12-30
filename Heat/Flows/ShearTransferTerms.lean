module

public import Heat.Flows.ShearTransferBasic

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

lemma valueLeading : leading (V).frame = M.i (leading P.frame) := by
  unfold leading
  rw [M.valueM,M.B,M.frameh]
  simp only [map_add,map_mul,map_ofNat]

lemma valueMiddle : middle (V).frame = M.i (middle P.frame) := by
  unfold middle
  rw [M.framef,M.frameA,M.valueM,M.frameR,M.B,M.frameh,M.frameD,M.frameQ,M.frameR]
  simp only [map_add,map_sub,map_mul,map_ofNat]

lemma valueLast : last (V).frame = M.i (last P.frame) := by
  unfold last
  rw [M.framef,M.frameA,M.valueL,M.frameR,M.B,M.frameP,M.frameR]
  simp only [map_add,map_sub,map_mul,map_ofNat]

end Extension

end Shear
end Moving
end Heat.Flows
