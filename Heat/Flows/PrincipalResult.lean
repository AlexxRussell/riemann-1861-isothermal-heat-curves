module

public import Heat.Flows.PrincipalSymmetry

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

/-- In the adapted frame the derivative in the original null
coordinate is nonzero, as is the derivative in the other coordinate. -/
theorem direction {x y : K} (hn : A.R x*A.D y ≠ A.R y*A.D x)
    (hx : A.fibre x = 0) (hx' : A.fibre (A.U.lap x) = 0)
    (hx'' : A.fibre (A.U.lap (A.U.lap x)) = 0)
    (hy : A.fibre y = 0) (hy' : A.fibre (A.U.lap y) = 0)
    (hy'' : A.fibre (A.U.lap (A.U.lap y)) = 0) :
    A.s ≠ 0 ∧ (∀ i j, A.U.dir i ((turn A.E A.s t).d j) = 0) ∧
      ∀ f, A.fibre f = 0 → A.fibre (A.U.walk (turn A.E A.s t).d f) = 0 := by
  have k := h.axes ht
  have h₁ := jet ht hx hx' hx''
  have h₂ := jet ht hy hy' hy''
  have h₃ := independent ht hn
  have hs := k.width (x := x) (y := y) ⟨h₁.value,h₂.value,h₃⟩
  have hu := k.parallel h₁ h₂ h₃
  rw [A.Z_eq t ht] at hu
  exact ⟨hs,hu.2⟩

end Adapted

end Principal
end Developable
end Moving
end Heat.Flows
