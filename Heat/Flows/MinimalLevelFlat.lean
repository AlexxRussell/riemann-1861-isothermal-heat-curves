module

public import Heat.Flows.MinimalLevelBounds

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

lemma flat_h : S.R S.h = 0 := by
  rw [h.toSystem.zero_eta (h.flat hl (h.constant hl)) (h.no_third hl),
    h.minimal hl,mul_zero]

lemma value_L : S.L = -(S.B*S.P)/2 := by
  rw [Frame.L,h.minimal hl,map_zero]
  ring

lemma rate_L : S.R S.L = 2*S.f*S.L := by
  have he := congrArg S.R (h.value_L hl)
  have ht := h.toSystem.toHyp.third
  rw [last,h.minimal hl] at ht
  have hb : S.R S.B = 2*S.f*S.B := by
    rw [Frame.B,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.flat_h hl,h.toSystem.toHyp.ro]
    ring
  rw [Moving.half,map_neg,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hb] at he
  linear_combination he/2-ht/4-S.f*h.value_L hl

end Chain

end Exceptional
end Shear
end Moving
end Heat.Flows
