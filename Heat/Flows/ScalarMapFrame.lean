module

public import Heat.Flows.ScalarMapMetric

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

lemma f : (V).f = M.i P.f := by
  rw [Patch.f,M.O,M.R,Patch.f,map_div₀,map_mul,map_ofNat]

lemma h : (V).h = M.i P.h := by
  rw [Patch.h,M.O,M.D,Patch.h,map_div₀,map_mul,map_ofNat]

lemma A : (V).A = M.i P.A := by
  rw [Patch.A,M.f,M.O,Patch.A,map_add,map_mul]
  rfl

lemma b : (V).b = M.i P.b := by
  rw [Patch.b,M.O,Patch.b,map_div₀,map_mul,map_ofNat]
  rfl

lemma B : (V).frame.B = M.i P.frame.B := by
  change (V).O*(V).h = M.i (P.O*P.h)
  rw [M.O,M.h,map_mul]

lemma dr : act (V).D (V).E.r = M.push (act P.D P.E.r) := by
  change act (W.walk (V).E.d) (V).E.r = _
  rw [M.d,M.r,M.action]
  rfl

lemma shear : (V).frame.x = M.i P.frame.x := by
  simp only [Patch.frame,M.dr,M.d,M.z,M.dot,M.A,M.b,map_mul,map_div₀,
    map_add,map_sub,map_ofNat]

lemma twist : (V).frame.β = M.i P.frame.β := by
  simp only [Patch.frame,M.dr,M.t,M.z,M.dot,map_mul]

lemma vertical : (V).frame.V = M.i P.frame.V := by
  simp only [Patch.frame,M.T,M.z,map_mul,map_ofNat,map_div₀]

end Extension

end Shear
end Moving
end Heat.Flows
