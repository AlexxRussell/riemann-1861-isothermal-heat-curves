module

public import Heat.Flows.PoleLaw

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

lemma first (h : Equations P) (he : P.B₀ y = 0) : RegularBalance P y := by
  intro p s _ l
  have hh : main P.δ y =
      P.F^3*(4*y+4)+P.F^2*(4*(y*P.δ y)+2*P.D y+4*P.δ y)+
        P.F*(P.δ (P.D y)-3*P.δ (P.δ y))-P.δ (P.δ (P.D y)) := by
    unfold main
    unfold Model.B₀ at he
    linear_combination -he
  have hf : Poly P.δ p P.F := .const h.flatF
  have h₄ : Poly P.δ p 4 := poly_num _ _ _
  rw [hh]
  exact (((Low.left hf.cube ((Low.left h₄ l.self).add (l.regular h₄))).add
    (Low.left hf.sq (((Low.left h₄ l.prod).add (Low.left (.const (d_two _)) l.side)).add
      (Low.left h₄ l.first)))).add
    (Low.left hf (l.side₁.sub (Low.left (.const (d_three _)) l.second)))).sub l.side₂

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
