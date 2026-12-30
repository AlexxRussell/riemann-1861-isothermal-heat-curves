module

public import Heat.Flows.PoleBound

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


namespace Pole
variable {P : Model K} {δ : Derivation ℤ K K}
    {p x y u v k a b c d f g s q w t : K}

variable [CharZero K]

theorem reduce (h : Equations P) (hi : P.i = P.j) (hf : P.F ≠ 0) :
    ∃ a b, Line P a ∧ Line P b ∧ P.l = a+P.j*b ∧
      P.B₀ a = 0 ∧ P.B₁ a b = 0 ∧ P.B₂ a b = 0 := by
  obtain ⟨X,a,b,hx,hn,ha,hb,hl⟩ := h.decompose hf
  obtain ⟨h₀,h₁,h₂⟩ := h.compare hi hf hx hn ha hb hl
  obtain ⟨ha',hb'⟩ := bound h hf hx hn ha hb h₀ h₂
  exact ⟨a,b,ha',hb',hl,h₀,h₁,h₂⟩

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
