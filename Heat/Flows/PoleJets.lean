module

public import Heat.Flows.PoleNegligible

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

def scale (p x : K) := x^2*p^3

/-- All terms of strictly lower pole order in the balance. -/
structure Lower (P : Model K) (p s y : K) : Prop where
  small : Reg P.δ p s 0
  self : Low P.δ p s y
  first : Low P.δ p s (P.δ y)
  second : Low P.δ p s (P.δ (P.δ y))
  side : Low P.δ p s (P.D y)
  side₁ : Low P.δ p s (P.δ (P.D y))
  side₂ : Low P.δ p s (P.δ (P.δ (P.D y)))
  sq : Low P.δ p s (y^2)
  prod : Low P.δ p s (y*P.δ y)
  prod₂ : Low P.δ p s (y*P.δ (P.δ y))
  energy : Low P.δ p s ((P.δ y)^2)

lemma Lower.regular (h : Lower P p s y) (ha : Poly P.δ p a) : Low P.δ p s a := by
  obtain ⟨_,he⟩ := ha
  unfold Low
  simpa only [zero_mul] using h.small.mul he

lemma poly_num (δ : Derivation ℤ K K) (p : K) (n : ℕ) [n.AtLeastTwo] :
    Poly δ p (OfNat.ofNat n : K) := .const (δ.map_natCast n)

lemma Poly.neg (ha : Poly δ p a) : Poly δ p (-a) := by
  obtain ⟨_,he⟩ := ha
  exact ⟨_,he.neg⟩

lemma Poly.cube (ha : Poly δ p a) : Poly δ p (a^3) := by rw [pow_succ]; exact ha.sq.mul ha

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
