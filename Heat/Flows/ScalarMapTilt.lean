module

public import Heat.Flows.ScalarMapRepeated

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

lemma tilt_square (u A B : K) : tiltSquare (V).frame (M.i u) (M.i A) (M.i B) =
    M.i (tiltSquare P.frame u A B) := by
  simp only [tiltSquare,Patch.frame,M.O,M.h,map_div₀,map_pow,map_mul]

lemma offset_map (u A B : K) : offset (V).frame (M.i u) (M.i A) (M.i B) =
    M.i (offset P.frame u A B) := by
  simp only [offset,M.B,map_div₀,map_mul]

lemma axis_map (y r : K) :
    axis (V).E (M.i y) (M.i r) = M.push (axis P.E y r) := by
  simp only [axis,M.d,M.t,M.r,M.add,M.smul,map_neg]

lemma descend {v : Vec K} (h : Fixed W (V).frame.T (M.push v)) :
    Fixed P.P P.frame.T v := by
  constructor
  · intro i
    apply M.injective
    rw [map_zero,← M.T_map]
    exact h.1 i
  · intro i j k
    apply M.injective
    rw [map_mul,map_mul,← M.dir,← M.dir]
    exact h.2 i j k

end Extension

end Shear
end Moving
end Heat.Flows
