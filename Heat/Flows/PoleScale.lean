module

public import Heat.Flows.PoleGrowth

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

namespace Growth

variable (h : Growth P p x k y a)
include h

lemma first : Reg P.δ p (x*p*P.δ y) (-(k*a)) := scaled h.head h.hp h.hk h.scale

lemma second : Reg P.δ p (x*p*p*P.δ (P.δ y)) (-((k+1)*(-(k*a)))) :=
  scaled h.first h.hp (by rw [map_add,h.hk,Derivation.map_one_eq_zero,zero_add])
    (more h.hp h.scale)

lemma third :
    Reg P.δ p (x*p*p*p*P.δ (P.δ (P.δ y))) (-((k+1+1)*(-((k+1)*(-(k*a)))))) :=
  scaled h.second h.hp (by rw [map_add,map_add,h.hk,Derivation.map_one_eq_zero,zero_add,zero_add])
    (more h.hp (more h.hp h.scale))

lemma side₁ : Poly P.δ p (x*p*p*P.δ (P.D y)) := by
  obtain ⟨_,he⟩ := h.side
  exact ⟨_,scaled he h.hp (by rw [map_add,h.hk,Derivation.map_one_eq_zero,zero_add])
    (more h.hp h.scale)⟩

lemma side₂ : Poly P.δ p (x*p*p*p*P.δ (P.δ (P.D y))) := by
  obtain ⟨_,he⟩ := h.side₁
  exact ⟨_,scaled he h.hp (by rw [map_add,map_add,h.hk,Derivation.map_one_eq_zero,zero_add,zero_add])
    (more h.hp (more h.hp h.scale))⟩

end Growth

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
