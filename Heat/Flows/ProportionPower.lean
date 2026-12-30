module

public import Heat.Flows.ProportionSpeed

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
lemma ri : (M).R (M).i = 2*(M).i*(M).w*(M).l := by
  rcases h.i with he|⟨he,_⟩
  · rw [he,h.rj]; ring
  rw [he,map_zero,mul_zero,zero_mul,zero_mul]

lemma gamma : (M).Γ = (M).L-(M).x^2-(M).i*(M).F*(M).l^2-(M).i*(M).R (M).l := by
  have he := h.power
  rw [h.A,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rx,d_two,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,smul_eq_mul,
    smul_eq_mul,d_two,h.ri] at he
  unfold Model.Γ Model.F
  linear_combination he/2

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
