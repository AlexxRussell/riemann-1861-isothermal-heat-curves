module

public import Heat.Flows.PoleDegree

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

theorem bound (h : Equations P) (hf : P.F ≠ 0) (hx : Line P x) (hn : x ≠ 0)
    (ha : Short P x a) (hb : Short P x b)
    (he : P.B₀ a = 0) (hu : P.B₂ a b = 0) : Line P a ∧ Line P b := by
  have hd := linear h hf ha.base (bounded h hx hn ha (first h he)) he
  have hk := bounded h hx hn hb (second h ha.base hd hu)
  exact ⟨⟨ha.base,hd⟩,hb.base,degree h hf ha.base hb.base hd hk hu⟩

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
