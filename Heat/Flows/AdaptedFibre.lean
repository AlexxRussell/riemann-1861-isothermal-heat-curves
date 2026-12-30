module

public import Heat.Flows.AdaptedThird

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

local notation "L" => adapted U E S a u A B Q C y H J

omit [CharZero K] in
lemma fibre (x : K) : (L).fibre x = J⁻¹*(1+y^2)*S.T x := by
  rw [Leaf.fibre_apply]
  change U.walk (tiltFrame E H J y).t x+y*U.walk (tiltFrame E H J y).d x = _
  rw [h.last,h.lateral]
  change J⁻¹*(S.T x+(-y)*S.D x)+y*(J⁻¹*(S.D x+y*S.T x)) = _
  ring

omit [CharZero K] in
lemma fibre_iff {x : K} : (L).fibre x = 0 ↔ S.T x = 0 := by
  have hn : 1+y^2 ≠ 0 := by
    intro he
    exact h.tilt.width (by rw [h.tilt.relation,he,mul_zero])
  rw [h.fibre]
  simp [hn,h.nz]

omit [CharZero K] in
lemma R (x : K) : (L).R x = H⁻¹*S.R x := by
  change U.walk (tiltFrame E H J y).r x = _
  rw [h.radial]
  rfl

omit [CharZero K] in
lemma D {x : K} (hx : S.T x = 0) : (L).D x = J⁻¹*S.D x := by
  change U.walk (tiltFrame E H J y).d x = _
  rw [h.lateral]
  change J⁻¹*(S.D x+y*S.T x) = _
  rw [hx,mul_zero,add_zero]

lemma th : S.T H = 0 := by
  have he := congrArg S.T h.normal
  rw [d_sq,h.tilt.frame.basic.tO] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero two_ne_zero h.scaled.nonzero)

lemma tj : S.T J = 0 := h.tilt.basic_root h.width

end Bundle

end Shear
end Moving
end Heat.Flows
