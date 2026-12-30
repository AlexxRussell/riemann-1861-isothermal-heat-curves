module

public import Heat.Flows.ShearLimitPositive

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

namespace Gauge
variable {S : Frame K} {a u c n v : K} [CharZero K] (h : Gauge S a u c n v)
include h

local notation "M" => (normalize S a u c n v)

omit [CharZero K] in
lemma negative (hf : (M).F = 0) : S.M = -S.O*S.h^2 := by
  have he := iw (S := S) (a := a) (u := u) (c := c) (n := n) (v := v)
  have hm : m S = -S.h := by
    apply mul_left_cancel₀ h.w_ne'
    unfold Model.F at hf
    linear_combination -he+S.h*hf
  rw [← h.scale,hm,Frame.B]
  ring

lemma active {P : Patch K} {x z : K} (hs : S = P.frame)
    (hr : P.Regular) (hi : Anisotropic K) (p : Jets P.P P.frame x z) :
    (M).i = (M).j := by
  rcases h.i with he|⟨he,_⟩
  · exact he
  have hm := h.no_zero hs hr hi p
  have hu := h.ih
  rw [he,zero_mul] at hu
  exact (mul_ne_zero (mul_ne_zero h.nn h.nz) hm hu.symm).elim

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
