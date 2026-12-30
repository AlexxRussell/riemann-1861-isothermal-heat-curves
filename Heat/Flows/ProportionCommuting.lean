module

public import Heat.Flows.ProportionHorizontal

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

lemma transport : n*S.R (n*w S c/S.h) = -(M).δ (M).l*(n*w S c/S.h) := by
  rw [h.dl,mul_add,mul_one,h.l]
  change n*S.R (n*w S c/S.h) = -(2*(n*a)-(n*w S c+n*(S.f+v)))*(n*w S c/S.h)
  simp only [Derivation.leibniz_div,Derivation.leibniz,smul_eq_mul,h.rn]
  have hn := h.h_ne
  field_simp
  linear_combination n^2*h.drift

lemma radial_commute (x : K) (hx : S.T x = 0) :
    (M).δ ((M).R x) = (M).R ((M).δ x)+(M).δ (M).l*(M).δ x := by
  have he := h.brackets.rd x
  rw [hx,mul_zero] at he
  change n*w S c/S.h*S.D (n*S.R x) =
    n*S.R (n*w S c/S.h*S.D x)+(M).δ (M).l*(n*w S c/S.h*S.D x)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dn,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul]
  linear_combination -(n*w S c/S.h)*n*he - S.D x*h.transport

lemma commute (x : K) (hx : S.T x = 0) :
    (M).δ ((M).D x) = (M).D ((M).δ x) := by
  rw [Model.horizontal,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_neg,
    h.radial_commute x hx,Model.horizontal]
  ring

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
