module

public import Heat.Flows.PrincipalBasis

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Principal

variable [CharZero K]

namespace Adapted
variable {A : Leaf K} (h : Adapted A)
include h

variable {t : K} (ht : t^2*(1+A.s^2) = 1)
include ht

lemma p : Angles (turn A.E A.s t) (A.F t).P (A.F t).a ((A.F t).l*A.w t) 0 := by
  have hi := ((h.r.add (h.d.smul A.s)).smul t).rotate h.metric ht
  have hn := nz ht
  convert hi using 1 <;> try rfl
  · change A.g*(1+A.s^2)/t*(t*A.y) = _
    rw [← mul_assoc (A.g*(1+A.s^2)/t),div_mul_cancel₀ _ hn,h.ks,h.js]
    linear_combination -A.g*A.y*(1+A.s^2)*ht
  · rw [h.ks,h.js]
    ring

lemma l : Angles (turn A.E A.s t) (A.F t).L (A.beta t) 0 0 := by
  have hi := ((h.d.add (h.r.smul (-A.s))).smul t).rotate h.metric ht
  convert hi using 1 <;> try rfl
  all_goals
    rw [h.ks,h.js]
    ring

lemma normal : Angles (turn A.E A.s t) A.N (A.omega t*A.w t) (A.F t).p (A.F t).q := by
  have hi := h.n.rotate h.metric ht
  convert hi using 1 <;> try rfl
  rw [Leaf.omega,Leaf.w,← mul_assoc,div_mul_cancel₀ _ (nz ht),h.ns]
  ring

end Adapted

end Principal
end Developable
end Moving
end Heat.Flows
