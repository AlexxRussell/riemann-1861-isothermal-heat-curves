module

public import Heat.Flows.ScalarMapRational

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


variable [CharZero K] {P : Patch K} {a u A B Q C y x z : K}

/-- Adjoin the two normalizing roots. The conclusion about the
unnormalized ruling descends through the injective field map. -/
theorem Tilt.descend (h : Tilt P.frame a u A B Q C y)
    (hr : P.Regular) (hi : Anisotropic K) (hx : Jets P.P P.frame x z) :
    A ≠ 0 ∧ Fixed P.P P.T (axis P.E y (Shear.offset P.frame u A B)) := by
  obtain ⟨L,hL,hz,W,M,J,t,hJ,ht⟩ := Extension.two_roots P.P B (1+tiltSquare P.frame u A B)⁻¹
  have hk : t^2*(1+tiltSquare (extendPatch P M).frame (M.i u) (M.i A) (M.i B)) = 1 := by
    rw [ht,M.tilt_square,map_inv₀,map_add,map_one]
    apply inv_mul_cancel₀
    simpa only [map_add,map_one] using M.nz (h.real hr hi)
  obtain ⟨hn,hf⟩ := (bundle (M.regular hr) (M.lift_tilt hr h) hJ).direction (M.jets hx) hk
  rw [M.offset_map,M.axis_map] at hf
  exact ⟨fun he => hn (by rw [he,map_zero]),M.descend hf⟩

end Shear
end Moving
end Heat.Flows
