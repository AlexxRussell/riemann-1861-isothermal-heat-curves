module

public import Heat.Flows.ProportionDeterminant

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

lemma heat {U : Space K} {E : Triad K} (r : Coordinates U E S) (k : Scales U E S)
    {x : K} (hx : S.T x = 0) (hl : S.T (U.lap x) = 0) :
    (M).j*U.lap x = (M).D ((M).D x)+2*(M).l*(M).D ((M).δ x)+
      ((M).A-(M).w*(M).l)*(M).D x+((M).R (M).l+
      ((M).A-(M).w*(M).l)*(M).l+(M).j*S.P*S.h/(M).w)*(M).δ x := by
  rw [h.raw r k hx hl,h.twice hx (h.affine r k hx hl),Model.radial _ x]
  ring

lemma eliminate {U : Space K} {E : Triad K} (r : Coordinates U E S) (k : Scales U E S)
    {x z : K} (p : Jets U S x z) :
    (M).J x z*((M).δ (M).l+2*(M).i*(M).l)+2*(M).δ ((M).J x z)*(M).l =
      (M).j*(M).wedge x z U.lap-(M).wedge x z (fun t ↦ (M).D ((M).D t))-
        (M).J x z*(M).w := by
  rw [Model.J,Model.wedge,Model.wedge,map_sub,Derivation.leibniz,Derivation.leibniz,
    h.affine r k p.x₀ p.x₁,h.affine r k p.z₀ p.z₁,h.commute _ p.x₀,h.commute _ p.z₀]
  simp only [smul_eq_mul]
  have ha := h.heat r k p.x₀ p.x₁
  have hb := h.heat r k p.z₀ p.z₁
  rw [h.trace] at ha hb
  linear_combination -(M).δ z*ha + (M).δ x*hb

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
