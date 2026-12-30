module

public import Heat.Flows.MinimalLevelScale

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

lemma model : Geometry.Minimal Y := by
  refine ⟨h.laws hl,rfl,rfl,?_,?_,?_⟩
  · change x^2*S.A = 0
    rw [h.minimal hl,mul_zero]
  · change (x^2)^2*S.B*S.P/2 = -((x^2)^2*S.L)
    rw [h.value_L hl]
    ring
  · change x^2*S.R ((x^2)^2*S.L) = 0
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,d_sq,
      h.toSystem.toHyp.rx,q,h.rate_L hl]
    ring

end Chain

end Exceptional
end Shear
end Moving
end Heat.Flows
