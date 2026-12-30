module

public import Heat.Flows.ShearNormalizeSpeed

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


namespace Exceptional
namespace Leading
variable {S : Frame K} {x : K} {P : Table K} [CharZero K] (h : Leading S x P)
include h

local notation "Y" => (Geometry.scale S (P.w x) 3 (1-P.s x))

lemma gauge : Geometry.Gauge S x (P.w x) 3 (1-P.s x) := by
  refine ⟨h.toSystem.toHyp,h.nw,h.tw,h.ew,?_,h.toSystem.zero_eta h.hd h.vanishing⟩
  rw [h.rw',←h.rq,q]
  ring

omit [CharZero K] in
lemma weights : P.l*x*P.w x = x^4 := by
  have hn := h.hl
  rw [Table.w]
  field_simp

lemma v : (Y).v = -3+2*P.s x := by
  have hi := h.velocity_form.2
  rw [Exceptional.v] at hi
  change P.w x*S.A = _
  apply mul_left_cancel₀ h.nx
  rw [←mul_assoc,h.weights,hi,Table.s]
  have hn := h.hl
  field_simp
  ring

lemma delta : (Y).δ = -1 := by
  rw [Geometry.Model.δ,h.v,show (Y).r = 1-P.s x from rfl]
  ring

end Leading

end Exceptional
end Shear
end Moving
end Heat.Flows
