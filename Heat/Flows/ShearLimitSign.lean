module

public import Heat.Flows.ShearLimitReal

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

lemma sign (h : Gauge P.frame a u c n v) (hr : FiveSquares K)
    (hf : (normalize P.frame a u c n v).F = 0) (hu : u = 0) :
    P.frame.L ≠ 0 ∧ P.frame.L ≠ a^2 := by
  have he := h.toData.shape
  rw [h.negative hf,h.value,hu,zero_mul,add_zero] at he
  have hh : P.frame.O = P.H^2 := rfl
  have hz : P.frame.z = P.P.grad P.s ⬝ᵥ P.P.grad P.s := rfl
  rw [hh,hz] at he
  constructor
  · intro hl
    apply h.beta_ne
    apply hr.speed (P.P.grad P.s) (b := a) (t := P.H*P.frame.h)
    linear_combination he+hl
  intro hl
  apply h.beta_ne
  apply hr.speed (P.P.grad P.s) (b := 0) (t := P.H*P.frame.h)
  linear_combination he+hl

end Proportion
end Shear
end Moving
end Heat.Flows
