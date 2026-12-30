module

public import Heat.Flows.ShearObstructionDerivative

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

namespace Geometry.Obstruction
namespace Flow
variable {s z a w : K} {Δ : Derivation ℤ K K} (h : Flow Δ s z a w)
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma first : Δ (F s z a w) = mult s z a*F s z a w+
    (32*a^2-8*gap s z)*P s z a w := by
  have h_3 : Δ 3 = 0 := numeral Δ 3
  have h_4 : Δ 4 = 0 := numeral Δ 4
  have h_5 : Δ 5 = 0 := numeral Δ 5
  have h_7 : Δ 7 = 0 := numeral Δ 7
  have h_8 : Δ 8 = 0 := numeral Δ 8
  have h_12 : Δ 12 = 0 := numeral Δ 12
  have h_13 : Δ 13 = 0 := numeral Δ 13
  have h_16 : Δ 16 = 0 := numeral Δ 16
  have h_19 : Δ 19 = 0 := numeral Δ 19
  have h_24 : Δ 24 = 0 := numeral Δ 24
  have h_32 : Δ 32 = 0 := numeral Δ 32
  have h_39 : Δ 39 = 0 := numeral Δ 39
  have h_40 : Δ 40 = 0 := numeral Δ 40
  have h_48 : Δ 48 = 0 := numeral Δ 48
  have h_60 : Δ 60 = 0 := numeral Δ 60
  have h_91 : Δ 91 = 0 := numeral Δ 91
  have h_96 : Δ 96 = 0 := numeral Δ 96
  have h_128 : Δ 128 = 0 := numeral Δ 128
  have h_132 : Δ 132 = 0 := numeral Δ 132
  have h_152 : Δ 152 = 0 := numeral Δ 152
  have h_168 : Δ 168 = 0 := numeral Δ 168
  have h_192 : Δ 192 = 0 := numeral Δ 192
  have h_270 : Δ 270 = 0 := numeral Δ 270
  have h_336 : Δ 336 = 0 := numeral Δ 336
  have h_448 : Δ 448 = 0 := numeral Δ 448
  have h_480 : Δ 480 = 0 := numeral Δ 480
  have h_528 : Δ 528 = 0 := numeral Δ 528
  have h_591 : Δ 591 = 0 := numeral Δ 591
  have h_752 : Δ 752 = 0 := numeral Δ 752
  have h_1080 : Δ 1080 = 0 := numeral Δ 1080
  simp only [F,f00,f10,f20,f30,f01,f11,f21,f02,map_add,map_sub,map_neg,Derivation.leibniz,
    smul_eq_mul,d_sq,pow3,pow4,
    h_3,h_4,h_5,h_7,h_8,h_12,h_13,h_16,h_19,h_24,
    h_32,h_39,h_40,h_48,h_60,h_91,h_96,h_128,h_132,h_152,
    h_168,h_192,h_270,h_336,h_448,h_480,h_528,h_591,h_752,h_1080,h.ds,h.dz,h.da,h.dw]
  unfold mult normal slope gap P p00 p10 p20 p01
  ring

end Flow

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
