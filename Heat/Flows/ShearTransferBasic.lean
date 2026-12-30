module

public import Heat.Flows.ShearNormalizeElimination
public import Heat.Flows.ShearLimitFraction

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

lemma frameR (y : K) : (V).frame.R (M.i y) = M.i (P.frame.R y) := M.R y
lemma frameD (y : K) : (V).frame.D (M.i y) = M.i (P.frame.D y) := M.D y
lemma frameA : (V).frame.A = M.i P.frame.A := M.A
lemma frameO : (V).frame.O = M.i P.frame.O := M.O
lemma frameP : (V).frame.P = M.i P.frame.P := rfl
lemma frameQ : (V).frame.Q = M.i P.frame.Q := by
  change M.i P.c-(V).h = M.i (P.c-P.h)
  rw [M.h,map_sub]
lemma framef : (V).frame.f = M.i P.frame.f := M.f
lemma frameh : (V).frame.h = M.i P.frame.h := M.h
lemma frameb : (V).frame.b = M.i P.frame.b := M.b

lemma valueL : (V).frame.L = M.i P.frame.L := by
  unfold Frame.L
  rw [M.framef,M.frameA,M.B,M.frameP,M.frameR]
  simp only [map_div₀,map_mul,map_sub,map_pow,map_ofNat]

lemma valueM : (V).frame.M = M.i P.frame.M := by
  unfold Frame.M
  rw [M.framef,M.frameb,M.frameR,M.B,M.frameQ,M.frameD,M.frameh]
  simp only [map_div₀,map_mul,map_add,map_sub,map_ofNat]

end Extension

end Shear
end Moving
end Heat.Flows
