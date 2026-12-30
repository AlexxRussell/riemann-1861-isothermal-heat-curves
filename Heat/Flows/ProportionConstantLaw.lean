module

public import Heat.Flows.ProportionAffine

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

omit [CharZero K] in
lemma raw {U : Space K} {E : Triad K} (r : Coordinates U E S) (k : Scales U E S)
    {x : K} (hx : S.T x = 0) (hl : S.T (U.lap x) = 0) :
    (M).j*U.lap x = (M).R ((M).R x)+((M).A-(M).w*(M).l)*(M).R x+
      ((M).j*S.P*S.h/(M).w)*(M).δ x := by
  rw [(laplacian r k h.toData hx hl).2,h.l]
  change n^2*S.O*((S.R (S.R x)+(S.A-S.f)*S.R x)/S.O+S.P*S.D x) =
    n*S.R (n*S.R x)+(n*S.A-n*(S.f+v))*(n*S.R x)+
    (n^2*S.O*S.P*S.h/(n*w S c))*(n*w S c/S.h*S.D x)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rn]
  have hn := h.nn
  have hw := h.w_ne
  have ho := h.o_ne
  have hh := h.h_ne
  field_simp
  ring

lemma trace : (M).A-(M).w*(M).l = (M).δ (M).l+(M).w+2*(M).i*(M).l := by
  rw [h.dl,h.A]
  ring

lemma twice {x : K} (hx : S.T x = 0) (hd : (M).δ ((M).δ x) = 0) :
    (M).R ((M).R x) = (M).D ((M).D x)+2*(M).l*(M).D ((M).δ x)+(M).R (M).l*(M).δ x := by
  have hr : ∀ z, (M).R z = 1*(M).D z+(M).l*(M).δ z := by
    intro z
    rw [one_mul,Model.radial]
  rw [second hr (h.commute _ hx) hd,Derivation.map_one_eq_zero]
  ring

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
