module

public import Heat.Flows.ShearNormalizeCoefficients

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

theorem model : Geometry.Leading Y (P.s x) := by
  have he : Geometry.Laws Y := by
    apply h.gauge.laws <;> rw [h.delta,map_neg,Derivation.map_one_eq_zero,neg_zero]
  refine ⟨he,rfl,rfl,h.v,h.g,h.j,h.hs,h.es,?_⟩
  change Geometry.side S (P.s x) = 0
  rw [Geometry.lateral,h.ts,mul_zero]

theorem exclude : False := h.model.exclude

end Leading

end Exceptional
end Shear
end Moving
end Heat.Flows
