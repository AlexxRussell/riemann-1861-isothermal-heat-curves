module

public import Heat.Flows.AdaptedFibre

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

lemma stableR (x : K) (hx : (L).fibre x = 0) : (L).fibre ((L).R x) = 0 := by
  rw [h.fibre_iff,h.R]
  simp [Derivation.leibniz,Derivation.leibniz_inv,h.th,
    h.tilt.frame.basic.preserveR _ (h.fibre_iff.mp hx)]

lemma stableD (x : K) (hx : (L).fibre x = 0) : (L).fibre ((L).D x) = 0 := by
  rw [h.fibre_iff,h.D (h.fibre_iff.mp hx)]
  simp [Derivation.leibniz,Derivation.leibniz_inv,h.tj,
    h.tilt.frame.basic.preserveD _ (h.fibre_iff.mp hx)]

omit [CharZero K] in
lemma h_ne : S.h ≠ 0 := by
  intro he
  exact h.tilt.frame.nonnormal (by rw [Frame.B,he,mul_zero])

omit [CharZero K] in
lemma independent {x z : K} (hx : S.T x = 0) (hz : S.T z = 0)
    (hn : S.R x*S.D z ≠ S.R z*S.D x) :
    (L).R x*(L).D z ≠ (L).R z*(L).D x := by
  rw [h.R,h.R,h.D hx,h.D hz]
  intro he
  apply hn
  apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero h.scaled.nonzero) (inv_ne_zero h.nz))
  linear_combination he

end Bundle

end Shear
end Moving
end Heat.Flows
