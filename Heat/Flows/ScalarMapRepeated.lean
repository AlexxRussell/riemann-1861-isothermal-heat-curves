module

public import Heat.Flows.ScalarMapJets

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


variable {L : Type*} [Field L] {P : Patch K} {W : Space L}

namespace Extension
variable (M : Extension P.P W)
local notation "V" => extendPatch P M

variable {a u A B Q C y : K}

lemma repeated (h : Repeated P.frame u A B Q C) :
    Repeated (V).frame (M.i u) (M.i A) (M.i B) (M.i Q) (M.i C) := by
  refine ⟨M.nz h.slope,M.nz h.scale,M.T_zero h.left,M.T_zero h.right,
    M.T_zero h.zero,M.T_zero h.basic,?_,?_⟩
  · rw [M.norm_map,h.square,M.parameter]
    simp only [map_neg,map_pow,map_mul,map_sub]
  · rw [M.vertical,M.parameter,M.twist]
    simpa only [map_mul,map_sub] using congrArg M.i h.ratio

lemma lift_tilt [CharZero L] (hr : P.Regular) (h : Tilt P.frame a u A B Q C y) :
    Tilt (V).frame (M.i a) (M.i u) (M.i A) (M.i B) (M.i Q) (M.i C) (M.i y) := by
  refine ⟨M.affine hr h.frame,M.repeated h.roots,M.nz h.width,M.nz h.nz,?_,?_,?_⟩
  · rw [M.parameter,h.relation,map_mul,map_add,map_one,map_pow]
  · rw [M.twist,M.parameter,h.twist,map_mul,map_mul,map_sub]
  · rw [M.vertical,M.parameter,h.vertical]
    simp only [map_mul,map_sub]

end Extension

end Shear
end Moving
end Heat.Flows
