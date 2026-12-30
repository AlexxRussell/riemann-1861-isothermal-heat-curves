module

public import Heat.Flows.DoubleNormal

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


namespace Proportion

open TranslationODE


open Nonzero
variable [CharZero K] {P : Patch K} {a u c n v x z : K}

/-- Vanishing discriminant, including a triple root, gives the
translation through the same descent as the uncancelled cubic. -/
theorem symmetry (h : Gauge P.frame a u c n v) (hr : P.Regular) (hi : Anisotropic K)
    (p : Jets P.P P.frame x z)
    (hu : (normalize P.frame a u c n v).U ≠ 0)
    (hd : disc (normalize P.frame a u c n v).x (normalize P.frame a u c n v).L
      (normalize P.frame a u c n v).U = 0) : Symmetry P := by
  obtain ⟨_,_,he⟩ := double_root h.toLaw (Gauge.u_ne hu) (h.discriminant hd)
  exact h.toAffine.symmetry he hr hi p

end Proportion
end Shear
end Moving
end Heat.Flows
