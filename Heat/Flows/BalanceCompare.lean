module

public import Heat.Flows.BalanceRational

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

namespace Equations
variable {P : Model K} {X Y Z a b c d f g x y z : K}
variable [CharZero K] (h : Equations P)
include h

theorem compare (hi : P.i = P.j) (hf : P.F ≠ 0)
    (hx : Line P X) (hn : X ≠ 0) (ha : Short P X a) (hb : Short P X b)
    (hl : P.l = a+P.j*b) : P.B₀ a = 0 ∧ P.B₁ a b = 0 ∧ P.B₂ a b = 0 := by
  obtain ⟨ha',hb',hc'⟩ := h.coefficients (ha.rational hx hn) (hb.rational hx hn)
    (h.horizontal ha hx hn) (h.horizontal hb hx hn)
  exact h.independent hi hf ha' hb' hc' (h.extract hi hl)

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
