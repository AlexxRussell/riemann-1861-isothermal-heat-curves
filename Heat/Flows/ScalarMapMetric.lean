module

public import Heat.Flows.ScalarMapOperations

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

lemma z : (V).z = M.i P.z := M.speed P.s
lemma O : (V).O = M.i P.O := (map_pow M.i P.H 2).symm

lemma r : (V).E.r = M.push P.E.r := by
  change (V).O • W.grad (M.i P.r) = M.push (P.O • P.P.grad P.r)
  rw [M.O,M.grad,M.smul]

lemma d : (V).E.d = M.push P.E.d := by
  change (V).z⁻¹ • W.grad (M.i P.s) = M.push (P.z⁻¹ • P.P.grad P.s)
  rw [M.z,M.grad,M.smul,map_inv₀]

lemma t : (V).E.t = M.push P.E.t := by
  change (M.i P.H/(V).z) • (W.grad (M.i P.r) ⨯₃ W.grad (M.i P.s)) =
    M.push ((P.H/P.z) • (P.P.grad P.r ⨯₃ P.P.grad P.s))
  rw [M.z,M.grad,M.grad,M.cross,M.smul,map_div₀]

lemma R (x : K) : (V).R (M.i x) = M.i (P.R x) := by
  change W.walk (V).E.r (M.i x) = _
  rw [M.r,M.walk]
  rfl

lemma D (x : K) : (V).D (M.i x) = M.i (P.D x) := by
  change W.walk (V).E.d (M.i x) = _
  rw [M.d,M.walk]
  rfl

lemma T (x : K) : (V).T (M.i x) = M.i (P.T x) := by
  change W.walk (V).E.t (M.i x) = _
  rw [M.t,M.walk]
  rfl

end Extension

end Shear
end Moving
end Heat.Flows
