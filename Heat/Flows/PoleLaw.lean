module

public import Heat.Flows.PoleNumerator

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


lemma slope (h : Equations P) (hy : P.T y = 0) (hd : P.δ (P.δ y) = 0) :
    P.δ (P.δ (P.D y)) = 0 := by
  rw [h.commute hy,h.commute (h.tδ hy),hd,map_zero]

lemma slope₂ (h : Equations P) (hy : P.T y = 0) (hd : P.δ (P.δ (P.δ y)) = 0) :
    P.δ (P.δ (P.δ (P.D y))) = 0 := by
  rw [h.commute hy,h.commute (h.tδ hy),h.commute (h.tδ (h.tδ hy)),hd,map_zero]

variable [CharZero K]

lemma bounded (h : Equations P) (hx : Line P x) (hn : x ≠ 0) (hy : Short P x y)
    (hb : RegularBalance P y) : P.δ (P.δ (P.δ y)) = 0 := by
  by_cases hd : P.δ x = 0
  · have he := hy.bound.flat hd
    simp only [Derivation.leibniz,smul_eq_mul,d_sq,hd,mul_zero,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hn)
  apply numerator h hx hd hy.base hb
  unfold Quartic
  rw [hy.bound.four,map_zero]

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
