module

public import Heat.Flows.EulerFormPlain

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


namespace Exceptional
namespace Expansion
variable {S : Frame K} {x a b A B c d f g i : K} [CharZero K]
  (H : Expansion S x a b A B c d f g i)
include H

lemma simple (h : Hyp S x) (k : Measured S x) (ha : a = 0) (hb : b ≠ 0) :
    ∃ y, Bound S x 3 y ∧ u S x = x*y := by
  have hc := (H.cb.pow 2).inv
  have hv : Bound S x 3 (d+x*(f+x*(g+x*i))) :=
    .more H.cd (.more H.cf (.more H.cg (.base H.ci)))
  refine ⟨_,hv.scale hc,h.resonant k (hc.mul H.cB) (c := (b^2)⁻¹*c) ?_ ?_ (hv.scale hc) ?_⟩
  · simp [Derivation.leibniz,hc.basic,H.tc]
  · simp [Derivation.leibniz,hc.fixed,H.dc]
  · have he := H.form
    rw [H.root ha,ha] at he
    have he' : x*u S x = (b^2)⁻¹*(B+x*(c+x*(d+x*(f+x*(g+x*i))))) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hb)
      rw [mul_inv_cancel_left₀ (pow_ne_zero _ hb)]
      apply mul_left_cancel₀ h.nz
      linear_combination he
    rw [he']
    ring

end Expansion

end Exceptional
end Shear
end Moving
end Heat.Flows
