module

public import Heat.Flows.AdaptedSecond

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

lemma third : Angles (tiltFrame E H J y) (U.walk (tiltFrame E H J y).t)
    (y*(u*A/H)) ((S.A/2-a-u*B)/H) (height S a u B Q C/J) := by
  rw [h.last]
  have hn := h.scaled.nonzero
  have hj := h.nz
  refine ((tangent_mixed h.conn).sum (side_mixed h.conn) (-y)).normalize h.scaled hj ?_ ?_ ?_
  · have he := h.tilt.remaining.1
    unfold param at he
    rw [he,← h.width]
    field_simp
  · have he := h.tilt.remaining.2
    unfold param at he
    rw [he,← h.width]
    field_simp
  · have he := h.tilt.height_eq
    unfold param at he
    change _+(S.T y+(-y)*S.D y)*S.z⁻¹ = _
    rw [he,h.width]
    field_simp

end Bundle

end Shear
end Moving
end Heat.Flows
