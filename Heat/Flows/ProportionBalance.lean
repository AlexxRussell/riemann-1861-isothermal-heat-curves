module

public import Heat.Flows.ProportionNormal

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

lemma flow : S.D S.f = S.h*(4*a-S.A-S.f-v-w S c) := by
  have he := h.wa.symm.trans h.rw_law
  rw [h.rh] at he
  have hd : w S c = S.O*S.h*c := rfl
  rw [hd] at he ⊢
  apply mul_left_cancel₀ (mul_ne_zero h.o_ne h.nz)
  linear_combination he

lemma shape : S.D S.f+2*m S*(S.f+v) = S.h*(2*a-S.f-v-w S c) := by
  linear_combination h.flow + h.alpha

lemma rb : S.R S.B = S.B*(S.f+4*a-S.A-v-w S c) := by
  rw [Frame.B,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ro,h.rh,h.flow]
  ring

lemma drift : S.R (w S c)*S.h-w S c*S.R S.h = -w S c*S.h*(2*a-S.f-w S c) := by
  rw [h.rw_law,h.rh,h.flow]
  ring

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
