module

public import Heat.Flows.MinimalLevelFlat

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
namespace Chain
variable {S : Frame K} {x : K} {P : Table K} {a b c d : Slice K}
  [CharZero K] (h : Chain S x P a b c d) (hl : P.l = 0)
include h hl

local notation "Y" => Geometry.scale S (x^2) 2 0

lemma gauge : Geometry.Gauge S x (x^2) 2 0 := by
  have k := h.toSystem.toHyp
  refine ⟨k,pow_ne_zero 2 k.nz,?_,?_,?_,?_⟩
  · rw [d_sq,k.tx,mul_zero]
  · rw [d_sq,k.ex]; ring
  · rw [d_sq,k.rx,q]; ring
  · rw [h.flat_h hl,h.minimal hl,mul_zero]

lemma laws : Geometry.Laws Y := by
  have he : (Y).δ = 0 := by
    change 2*0+x^2*S.A = 0
    rw [h.minimal hl]; ring
  apply (h.gauge hl).laws <;> rw [he,map_zero]

end Chain

end Exceptional
end Shear
end Moving
end Heat.Flows
