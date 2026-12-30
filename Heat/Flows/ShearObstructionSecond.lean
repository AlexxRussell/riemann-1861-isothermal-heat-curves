module

public import Heat.Flows.ShearObstructionFirst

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
set_option maxHeartbeats 7000000 in
lemma second : Δ (P s z a w) = 4*gap s z*U s z a w := by
  have h_2 : Δ 2 = 0 := numeral Δ 2
  have h_3 : Δ 3 = 0 := numeral Δ 3
  have h_4 : Δ 4 = 0 := numeral Δ 4
  have h_8 : Δ 8 = 0 := numeral Δ 8
  have h_15 : Δ 15 = 0 := numeral Δ 15
  have h_20 : Δ 20 = 0 := numeral Δ 20
  have h_24 : Δ 24 = 0 := numeral Δ 24
  have h_33 : Δ 33 = 0 := numeral Δ 33
  have h_69 : Δ 69 = 0 := numeral Δ 69
  have h_72 : Δ 72 = 0 := numeral Δ 72
  have h_76 : Δ 76 = 0 := numeral Δ 76
  have h_90 : Δ 90 = 0 := numeral Δ 90
  have h_117 : Δ 117 = 0 := numeral Δ 117
  have h_144 : Δ 144 = 0 := numeral Δ 144
  have h_384 : Δ 384 = 0 := numeral Δ 384
  have h_448 : Δ 448 = 0 := numeral Δ 448
  have h_512 : Δ 512 = 0 := numeral Δ 512
  have h_532 : Δ 532 = 0 := numeral Δ 532
  have h_768 : Δ 768 = 0 := numeral Δ 768
  have h_1008 : Δ 1008 = 0 := numeral Δ 1008
  have h_1101 : Δ 1101 = 0 := numeral Δ 1101
  have h_1576 : Δ 1576 = 0 := numeral Δ 1576
  have h_2344 : Δ 2344 = 0 := numeral Δ 2344
  have h_2964 : Δ 2964 = 0 := numeral Δ 2964
  have h_3376 : Δ 3376 = 0 := numeral Δ 3376
  have h_3579 : Δ 3579 = 0 := numeral Δ 3579
  have h_3684 : Δ 3684 = 0 := numeral Δ 3684
  have h_3744 : Δ 3744 = 0 := numeral Δ 3744
  have h_5331 : Δ 5331 = 0 := numeral Δ 5331
  have h_8484 : Δ 8484 = 0 := numeral Δ 8484
  have h_8672 : Δ 8672 = 0 := numeral Δ 8672
  simp only [P,p00,p10,p20,p01,map_add,map_sub,map_neg,Derivation.leibniz,smul_eq_mul,
    d_sq,pow3,pow4,pow5,
    h_2,h_3,h_4,h_8,h_15,h_20,h_24,h_33,h_69,h_72,
    h_76,h_90,h_117,h_144,h_384,h_448,h_512,h_532,h_768,h_1008,
    h_1101,h_1576,h_2344,h_2964,h_3376,h_3579,h_3684,h_3744,h_5331,h_8484,
    h_8672,h.ds,h.dz,h.da,h.dw]
  unfold normal slope gap U u00 u10 u20 u01 u11
  ring

end Flow

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
