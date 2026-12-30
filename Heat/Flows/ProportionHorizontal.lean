module

public import Heat.Flows.ProportionWidth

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
lemma rj : (M).R (M).j = 2*(M).j*((M).w*(M).l) := by
  rw [h.l]
  change n*S.R (n^2*S.O) = 2*(n^2*S.O)*(n*(S.f+v))
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,h.rn,h.ro]
  ring

lemma rw : (M).R (M).w = -2*(M).i*(M).l*(M).w := by
  have he := h.A
  change n*S.A = 2*(n*a)+2*(M).i*(M).l at he
  change n*S.R (n*w S c) = -2*(M).i*(M).l*(n*w S c)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rn,h.rw_law]
  linear_combination -n*w S c*he

lemma Dj : (M).D (M).j = 0 := by rw [Model.horizontal,h.rj,h.dj]; ring

lemma Dw : (M).D (M).w = 0 := by rw [Model.horizontal,h.rw,h.dw]; ring

lemma Di : (M).D (M).i = 0 := by
  rcases h.i with he|⟨he,_⟩
  · rw [he,h.Dj]
  rw [he,map_zero]

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
