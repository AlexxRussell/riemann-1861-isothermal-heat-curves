module

public import Heat.Flows.ZeroParameterReciprocal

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


namespace Vanishing
variable {P : Model K} {X Y Z a b c d f g x y z : K}

lemma integral_quartic (hx : Line P X) (hy : Line P Y) (hz : Line P Z)
    (hg : P.δ g = 2) (he : P.δ (X^2*y) = X*(Z-g*Y+X)) :
    Pole.Quartic P.δ (X^2*y) := by
  unfold Pole.Quartic
  rw [he]
  simp [map_sub,Derivation.leibniz,smul_eq_mul,hx.two,hy.two,hz.two,hg,d_two]

lemma constant_slope (hn : X ≠ 0) (hx : P.δ X = 0) (hy : Line P Y) (hz : Line P Z)
    (hg : P.δ g = 2) (he : P.δ (X^2*y) = X*(Z-g*Y+X)) :
    P.δ (P.δ (P.δ (P.δ y))) = 0 := by
  have hd := congrArg P.δ (congrArg P.δ (congrArg P.δ he))
  rw [Derivation.leibniz,d_sq,smul_eq_mul,smul_eq_mul,hx] at hd
  simpa [Derivation.leibniz,smul_eq_mul,hx,hy.two,hz.two,hg,d_two,hn] using hd

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
