module

public import Heat.Flows.ProportionElimination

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
/-- An affine numerator, annihilated by the fibre derivative. -/
structure Line (P : Model K) (x : K) : Prop where
  base : P.T x = 0
  two : P.δ (P.δ x) = 0

structure Span (P : Model K) (X Y Z : K) : Prop where
  ne : X ≠ 0
  jacobian : Line P X
  radial : Line P Y
  heat : Line P Z
  eqn : X*(P.δ P.l+2*P.i*P.l)+2*P.δ X*P.l = P.j*Z-Y-X*P.w

namespace Gauge
variable {S : Frame K} {a u c n v : K} [CharZero K] (h : Gauge S a u c n v)
include h

local notation "M" => (normalize S a u c n v)

lemma along {x : K} (hx : Line M x) : Line M ((M).D x) :=
  ⟨h.tD hx.base,h.line hx.base hx.two⟩

omit [CharZero K] in
lemma combine {x z y b : K} (hx : Line M x) (hz : Line M z)
    (hy : Line M y) (hb : Line M b) :
    Line M ((M).δ z*y-(M).δ x*b) := by
  refine ⟨?_,combination hz.two hx.two hy.two hb.two⟩
  change S.T ((M).δ z*y-(M).δ x*b) = 0
  have ht : S.T y = 0 := hy.base
  have hk : S.T b = 0 := hb.base
  simp [Derivation.leibniz,h.tδ hz.base,h.tδ hx.base,ht,hk]

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
