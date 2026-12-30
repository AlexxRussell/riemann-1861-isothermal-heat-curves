module

public import Heat.Flows.ScalarMapFrame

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

lemma parameter : param (V).frame = M.i (param P.frame) := by
  change (V).z⁻¹ = M.i P.z⁻¹
  rw [M.z,map_inv₀]

lemma norm_map : norm (V).frame = M.i (norm P.frame) := by
  rw [norm,norm,M.parameter,M.twist,map_mul,map_pow]

lemma T_map (x : K) : (V).frame.T (M.i x) = M.i (P.frame.T x) := M.T x

lemma T_zero {x : K} (hx : P.frame.T x = 0) : (V).frame.T (M.i x) = 0 := by
  rw [M.T_map,hx,map_zero]

lemma affine [CharZero L] {a u : K} (hr : P.Regular) (h : Affine P.frame a u) :
    Affine (V).frame (M.i a) (M.i u) := by
  have e := M.regular hr
  refine ⟨⟨e.basic,e.curvature,?_⟩,?_,e.brackets,M.T_zero h.base,M.T_zero h.slope,?_⟩
  · change (V).b = 0
    rw [M.b,show P.b = 0 from h.zero,map_zero]
  · rw [M.B]
    exact M.nz h.nonnormal
  · rw [M.shear,h.value,map_add,map_mul,M.parameter]

end Extension

end Shear
end Moving
end Heat.Flows
