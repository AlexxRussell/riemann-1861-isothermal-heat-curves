module

public import Heat.Flows.EulerFormSpeed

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

lemma plain (h : Hyp S x) (k : Measured S x) (hb : b = 0) :
    ∃ y, Bound S x 3 y ∧ u S x = x*y := by
  obtain ⟨hc,hg,hi⟩ := H.flat hb
  have hn := H.nz
  rw [hb,mul_zero,add_zero] at hn
  have he := H.form
  rw [hb,mul_zero,add_zero,hg,hi,zero_mul,zero_mul,add_zero,add_zero] at he
  have hy : Bound S x 4 (a^2*u S x) := by
    rw [he]
    convert Bound.more H.cA (.more H.cB (.more ⟨H.tc,hc⟩ (.more H.cd (.base H.cf)))) using 1
    ring
  have hu := hy.scale (H.ca.pow 2).inv
  rw [inv_mul_cancel_left₀ (pow_ne_zero _ hn)] at hu
  exact h.remove_initial k hu

end Expansion

end Exceptional
end Shear
end Moving
end Heat.Flows
