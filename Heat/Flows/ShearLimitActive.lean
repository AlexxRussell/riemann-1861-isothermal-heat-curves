module

public import Heat.Flows.ShearLimitSign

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

open TranslationODE

variable [CharZero K] {P : Patch K} {a u c n v x z : K}

lemma nonzero (h : Gauge P.frame a u c n v) (hr : FiveSquares K)
    (hf : (normalize P.frame a u c n v).F = 0)
    (hd : Nonzero.disc a P.frame.L (6*P.frame.M*u) = 0) : u ≠ 0 := by
  intro hu
  obtain ⟨ha,hb⟩ := sign h hr hf hu
  apply mul_ne_zero (mul_ne_zero (by norm_num : (4:K) ≠ 0) ha) (pow_ne_zero 2 (sub_ne_zero.mpr hb))
  rw [hu] at hd
  unfold Nonzero.disc at hd
  linear_combination hd

end Proportion
end Shear
end Moving
end Heat.Flows
