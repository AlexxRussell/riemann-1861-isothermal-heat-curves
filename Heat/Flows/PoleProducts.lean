module

public import Heat.Flows.PoleDegrees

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

def main (δ : Derivation ℤ K K) (y : K) :=
  y*δ (δ (δ y))+3*δ y*δ (δ y)

lemma leading (h : Growth P p x k y a) :
    Reg P.δ p (scale p x * main P.δ y) (-(2*k*(k+1)*(2*k+1)*a^2)) := by
  have hv := h.head.mul h.third
  have hw := ((Reg.basic (d_three P.δ)).mul h.first).mul h.second
  convert hv.add hw using 1
  · unfold scale main
    ring
  ring

/-- The same obstruction applies to each of the two scalar coefficients
and to the zero-F equation after dividing by j. -/
def RegularBalance (P : Model K) (y : K) :=
  ∀ ⦃p s⦄, P.δ p = 1 → Lower P p s y → Low P.δ p s (main P.δ y)

variable [CharZero K]

lemma vanish (h : Growth P p x k y a) (he : RegularBalance P y) :
    2*k*(k+1)*(2*k+1)*a^2 = 0 := by
  have hu : Reg P.δ p (scale p x*main P.δ y) 0 := he h.hp (lower h)
  have h₀ := ((leading h).sub hu).vanish h.hp (sub_self _)
  simpa only [sub_zero,neg_eq_zero] using h₀

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
