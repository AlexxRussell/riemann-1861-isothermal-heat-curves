module

public import Heat.Flows.MovingJacobi

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


variable {S : Frame K}

namespace Shear
variable [CharZero K]

structure Data (S : Frame K) : Prop where
  basic : Basic S
  curvature : Curvature S
  zero : S.b = 0

variable (H : Data S)
include H

omit [CharZero K] in
lemma Data.w : S.w = 0 := by rw [Frame.w,H.zero,zero_mul]

lemma Data.shape : S.x^2 + S.β^2 = S.L + S.M*S.z := by
  simpa only [H.w,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    using H.basic.shape H.curvature

lemma Data.rz : S.R S.z = -(S.A+2*S.x)*S.z := by
  rw [H.basic.rz,Frame.α,H.w]
  ring

lemma Data.rb : S.R S.β = (S.f-S.A+2*S.x)*S.β-S.B*S.z*S.V := by
  rw [H.curvature.rb,Frame.γ]
  ring

lemma Data.rx : S.R S.x = 2*S.x^2-2*S.L-S.M*S.z+(S.f-S.A)*S.x+
    S.B*S.P/2+S.B*S.z*(S.Q-S.Y) := by
  rw [H.basic.rx H.curvature]
  linear_combination -H.shape

lemma Data.side : S.z*S.R S.F = S.R S.P + (S.A + 2*S.x)*S.P + S.z*S.R S.Q := by
  have hh := congrArg S.R H.basic.zF
  simp only [map_add,Derivation.leibniz,smul_eq_mul,H.rz] at hh
  linear_combination hh + (S.A+2*S.x)*H.basic.zF

end Shear
end Moving
end Heat.Flows
