module

public import Heat.Flows.ProportionLaws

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

theorem equations {U : Space K} {E : Triad K} (r : Coordinates U E S) (k : Scales U E S)
    {x z : K} (p : Jets U S x z) : Equations M := by
  refine ⟨h.j_ne,h.w_ne',h.i,?_,?_,?_,h.tl,h.dj,h.di,h.dw,h.Dj,h.Di,h.Dw,
    fun ht ↦ h.tδ ht,fun ht ↦ h.tD ht,fun ht ↦ h.commute _ ht,h.dl,h.A,h.rx,h.rL,h.gamma,
    h.transverse,h.force,h.mixed,h.span r k p⟩
  · change S.T (n^2*S.O) = 0
    simp [Derivation.leibniz,h.tn,h.basic.tO]
  · change S.T (n*rate S c*S.O) = 0
    simp [Derivation.leibniz,h.tn,h.trate,h.basic.tO]
  · change S.T (n*w S c) = 0
    simp [Derivation.leibniz,h.tn,h.tw]

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
