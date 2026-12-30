module

public import Heat.Flows.ProportionWronskian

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


namespace Proportion
namespace Gauge
variable {S : Frame K} {a u c n v : K} [CharZero K] (h : Gauge S a u c n v)
include h

local notation "M" => (normalize S a u c n v)

lemma span {U : Space K} {E : Triad K} (r : Coordinates U E S) (k : Scales U E S)
    {x z : K} (p : Jets U S x z) : ∃ X Y Z, Span M X Y Z := by
  have hx : Line M x := ⟨p.x₀,h.affine r k p.x₀ p.x₁⟩
  have hz : Line M z := ⟨p.z₀,h.affine r k p.z₀ p.z₁⟩
  have hy : Line M (U.lap x) := ⟨p.x₁,h.affine r k p.x₁ p.x₂⟩
  have hb : Line M (U.lap z) := ⟨p.z₁,h.affine r k p.z₁ p.z₂⟩
  exact ⟨(M).J x z,(M).wedge x z (fun t ↦ (M).D ((M).D t)),(M).wedge x z U.lap,
    h.independent p.independent,h.combine hx hz (h.along hx) (h.along hz),
    h.combine hx hz (h.along (h.along hx)) (h.along (h.along hz)),
    h.combine hx hz hy hb,h.eliminate r k p⟩

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
