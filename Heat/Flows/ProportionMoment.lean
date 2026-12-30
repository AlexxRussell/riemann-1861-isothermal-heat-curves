module

public import Heat.Flows.ProportionConstant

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
def w (S : Frame K) (c : K) := S.B*c
def rate (S : Frame K) (c : K) := c*m S

variable {S : Frame K} {a u c : K}

variable [CharZero K] (h : Law S a u c)
include h

lemma Law.rate_r :
    S.R (rate S c) = -S.f*rate S c+c*S.h*(S.A/2-a) := by
  rw [rate,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rc,h.rm_explicit,← h.scale]
  ring

lemma Law.balance :
    m S*S.R S.h+S.h*S.R (m S) = (-S.A-2*w S c+6*a)*(m S*S.h) := by
  have he := congrArg S.R h.scale
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rshape.2,← h.scale,Frame.B,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ro] at he
  apply mul_left_cancel₀ h.o_ne
  unfold w Frame.B
  linear_combination he

lemma Law.wa : S.R (w S c) =
    (S.f-2*a+w S c)*w S c+S.O*c*S.R S.h := by
  rw [w,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rc,Frame.B,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,h.ro]
  ring

omit [CharZero K] in
lemma Law.w_ne : w S c ≠ 0 := mul_ne_zero h.nonnormal h.nz

omit h [CharZero K] in
lemma equilibrium (S : Frame K) (c : K) : w S c*m S = rate S c*S.O*S.h := by
  unfold w rate Frame.B
  ring

end Proportion
end Shear
end Moving
end Heat.Flows
