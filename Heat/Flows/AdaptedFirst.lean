module

public import Heat.Flows.AdaptedBundle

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

namespace Bundle
variable {U : Space K} {E : Triad K} {S : Frame K}
  {a u A B Q C y H J : K} (h : Bundle U E S a u A B Q C y H J)
include h

lemma first : Angles (tiltFrame E H J y) (U.walk (tiltFrame E H J y).r)
    (-S.h/J) (y*(S.h/J)) (y*(u*A/H)) := by
  rw [h.radial]
  have hn := h.scaled.nonzero
  have hj := h.nz
  refine (radial_mixed h.conn).normalize h.scaled hn ?_ ?_ ?_
  · rw [Frame.B,← h.normal]
    field_simp
    ring
  · rw [Frame.B,← h.normal]
    field_simp
    ring
  · have he := h.tilt.turn
    unfold param at he
    rw [h.width,he]
    field_simp

end Bundle

end Shear
end Moving
end Heat.Flows
