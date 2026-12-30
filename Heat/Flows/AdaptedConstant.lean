module

public import Heat.Flows.AdaptedAxis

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

namespace Bundle
variable {U : Space K} {E : Triad K} {S : Frame K}
  {a u A B Q C y H J : K} (h : Bundle U E S a u A B Q C y H J)
include h

local notation "L" => adapted U E S a u A B Q C y H J

lemma slope : (L).s = u*A*J/(H*S.h) := by
  change u*A/H/(S.h/J) = _
  have hh := h.h_ne
  have hj := h.nz
  have hn := h.scaled.nonzero
  field_simp

lemma offset_eq : offset S u A B = (L).s*J/H := by
  have hh := h.h_ne
  have hj := h.nz
  have hn := h.scaled.nonzero
  rw [h.slope,offset,Frame.B,← h.normal,← h.width]
  field_simp

lemma turn_axis (t : K) :
    (Principal.turn (L).E (L).s t).d = (t/J) • axis E y (offset S u A B) := by
  have hj := h.nz
  have hn := h.scaled.nonzero
  rw [h.offset_eq]
  change t • (J⁻¹ • (E.d+y • E.t)+(-(L).s) • (H⁻¹ • E.r)) = _
  funext i
  simp only [axis,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp

lemma square : (L).s^2 = (u*A)^2*B/(S.O*S.h^2) := by
  rw [h.slope,div_pow,mul_pow,mul_pow H,h.width,h.normal]

end Bundle

end Shear
end Moving
end Heat.Flows
