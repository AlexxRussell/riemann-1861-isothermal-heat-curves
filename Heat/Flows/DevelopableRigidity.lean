module

public import Heat.Flows.DevelopableEliminate

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable {T δ : Derivation ℤ K K} {z x y a b c d e f u v : K}

namespace Laws

variable {F : Plane K} (h : Laws F)
include h

/-- On a developable patch the snapshot test forces the principal
kernel to be parallel. No analytic continuation around a pole is needed. -/
theorem rigidity [CharZero K] {r : K}
    (hx : F.δ (F.δ x) = 0) (hy : F.δ (F.δ y) = 0)
    (hu : F.δ (F.δ (F.lap r x)) = 0) (hv : F.δ (F.δ (F.lap r y)) = 0)
    (hn : F.P x * F.L y ≠ F.P y * F.L x) :
    F.a = 0 ∧ F.q = 0 := by
  refine h.obstruction (combination hy hx (h.affine hx) (h.affine hy)) ?_ (h.eliminate hx hy hu hv)
  intro he
  apply hn
  rw [h.dir x,h.dir y,ruling x,ruling y]
  have hs := h.width
  field_simp
  linear_combination -F.l*he

end Laws

end Developable
end Moving
end Heat.Flows
