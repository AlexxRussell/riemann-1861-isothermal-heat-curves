module

public import Heat.Flows.ProportionLaplacian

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

lemma dk : S.D (n*w S c/S.h) = (S.Q+S.h)*(n*w S c/S.h) := by
  rw [Derivation.leibniz_div,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dn,h.d_w,h.dh]
  have hn := h.h_ne
  field_simp
  ring

lemma affine {U : Space K} {E : Triad K} (r : Coordinates U E S) (k : Scales U E S)
    {x : K} (hx : S.T x = 0) (hl : S.T (U.lap x) = 0) :
    (M).δ ((M).δ x) = 0 := by
  have he := (laplacian r k h.toData hx hl).1
  change n*w S c/S.h*S.D (n*w S c/S.h*S.D x) = 0
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dk]
  linear_combination (n*w S c/S.h)^2*he

omit [CharZero K] in
lemma tl : S.T (M).l = 0 := by
  change S.T ((S.f+v)/w S c) = 0
  simp [Derivation.leibniz_div,h.basic.tf,h.tv,h.tw]

omit [CharZero K] in
lemma tδ {x : K} (hx : S.T x = 0) : S.T ((M).δ x) = 0 := by
  change S.T (n*w S c/S.h*S.D x) = 0
  simp [Derivation.leibniz,Derivation.leibniz_div,h.tn,h.tw,h.basic.th,h.basic.preserveD _ hx]

omit [CharZero K] in
lemma tD {x : K} (hx : S.T x = 0) : S.T ((M).D x) = 0 := by
  rw [Model.horizontal]
  change S.T (n*S.R x+(-(M).l)*(M).δ x) = 0
  simp [Derivation.leibniz,h.tn,h.basic.preserveR _ hx,h.tδ hx,h.tl]

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
