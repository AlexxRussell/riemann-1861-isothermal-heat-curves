module

public import Heat.Flows.PoleJets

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

lemma lower (h : Growth P p x k y a) : Lower P p (scale p x) y := by
  have hz : Reg P.δ p p 0 := Reg.param
  have hw : Poly P.δ p (x*y) := ⟨_,h.head⟩
  have hu : Poly P.δ p (x*p*P.δ y) := ⟨_,h.first⟩
  have hv : Poly P.δ p (x*p*p*P.δ (P.δ y)) := ⟨_,h.second⟩
  unfold scale
  refine ⟨?_,Low.from_scale h.x0.erase.erase.erase hw (by ring),
    Low.from_scale h.x0.erase.erase hu (by ring),Low.from_scale h.x0.erase hv (by ring),
    Low.from_scale h.x0.erase.erase h.side (by ring),
    Low.from_scale h.x0.erase h.side₁ (by ring),Low.from_scale h.x0 h.side₂ (by ring),
    ?_,Low.pair hz.erase hw hu (by ring),Low.pair hz hw hv (by ring),?_⟩
  · rw [show x^2*p^3 = p*(p*(p*x^2)) by ring]
    exact h.x0.sq.erase.erase.erase
  · rw [pow_two y]
    exact Low.pair hz.erase.erase hw hw (by ring)
  · rw [pow_two (P.δ y)]
    exact Low.pair hz hu hu (by ring)

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
