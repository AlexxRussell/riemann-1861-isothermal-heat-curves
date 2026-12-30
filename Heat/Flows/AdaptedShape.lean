module

public import Heat.Flows.AdaptedRotation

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

variable [CharZero K]
variable {S : Frame K} {a u A B Q C y : K}

namespace Tilt
variable (p : Tilt S a u A B Q C y)
include p

lemma offset : a = -u*A-u*B/2 := by
  linear_combination p.frame.trace_shear p.roots/2

lemma principal :
    S.α*param S+y*(S.β*param S)+y*(S.β*param S+y*(S.γ*param S)) =
      B*(S.A/2+a+u*B) ∧
    S.β*param S+y*(S.γ*param S)-y*(S.α*param S+y*(S.β*param S)) =
      B*(y*(u*A)) := by
  rw [Frame.α,Frame.γ,p.frame.w,p.frame.value,p.twist,p.offset,p.relation]
  constructor <;> ring

lemma remaining :
    S.β*param S+(-y)*(S.α*param S)+y*(S.γ*param S+(-y)*(S.β*param S)) =
      B*(y*(u*A)) ∧
    S.γ*param S+(-y)*(S.β*param S)-y*(S.β*param S+(-y)*(S.α*param S)) =
      B*(S.A/2-a-u*B) := by
  rw [Frame.α,Frame.γ,p.frame.w,p.frame.value,p.twist,p.offset,p.relation]
  constructor <;> ring

end Tilt

end Shear
end Moving
end Heat.Flows
