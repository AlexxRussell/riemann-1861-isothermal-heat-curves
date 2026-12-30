module

public import Heat.Flows.DevelopableFirst

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable [CharZero K]

namespace Laws

variable {F : Plane K} (h : Laws F)
include h

/-- A nonvanishing affine first derivative from two spanning snapshots
rules out a moving pole of the curvature. -/
theorem obstruction {x : K} (hx : F.δ (F.δ x) = 0) (hn : x ≠ 0)
    (he : test F.δ (F.G*x+2*F.B*F.δ x) = 0) :
    F.a = 0 ∧ F.q = 0 := by
  have ha : F.a = 0 := by
    by_contra hab
    by_cases hu : F.e+F.c = 0
    · exact h.first hab hu hx hn he
    exact h.third hab hu hx hn he
  have hi := h.va
  rw [ha,map_zero,zero_add] at hi
  exact ⟨ha,(mul_eq_zero.mp hi.symm).resolve_left (neg_ne_zero.mpr h.nz)⟩

end Laws

end Developable
end Moving
end Heat.Flows
