module

public import Heat.Flows.ScalarMapReal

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


variable {P : Patch K} {a u A B Q C y x z : K}

lemma Tilt.real (h : Tilt P.frame a u A B Q C y) (hr : P.Regular) (hi : Anisotropic K) :
    1+tiltSquare P.frame u A B ≠ 0 := by
  intro he
  have m : Metric P.E P.frame.O P.frame.z := hr.metric
  apply axis_ne m (Shear.offset P.frame u A B) y
  apply hi
  rw [axis_length m h.frame.nonnormal h.relation,he,mul_zero]

lemma bundle [CharZero K] (hr : P.Regular) (h : Tilt P.frame a u A B Q C y)
    {J : K} (hj : J^2 = B) : Bundle P.P P.E P.frame a u A B Q C y P.H J :=
  ⟨hr.coordinates,hr.coordinates.connection hr.scales,h,rfl,hj⟩

end Shear
end Moving
end Heat.Flows
