module

public import Heat.Flows.PoleScale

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

/-- Vanishing after multiplication by the specified weight. -/
def Low (δ : Derivation ℤ K K) (p s y : K) := Reg δ p (s*y) 0

namespace Low

lemma add (ha : Low δ p s a) (hb : Low δ p s b) : Low δ p s (a+b) := by
  unfold Low at *
  rw [mul_add]
  simpa only [add_zero] using ha.add hb

lemma sub (ha : Low δ p s a) (hb : Low δ p s b) : Low δ p s (a-b) := by
  unfold Low at *
  rw [mul_sub]
  simpa only [sub_zero] using ha.sub hb

lemma left (ha : Poly δ p a) (hb : Low δ p s b) : Low δ p s (a*b) := by
  obtain ⟨_,hh⟩ := ha
  unfold Low at *
  rw [mul_left_comm]
  simpa only [mul_zero] using hh.mul hb

lemma right (ha : Low δ p s a) (hb : Poly δ p b) : Low δ p s (a*b) :=
  mul_comm b a ▸ left hb ha

lemma from_scale (hs : Reg δ p x 0) (ha : Poly δ p (t*a)) (he : s = x*t) :
    Low δ p s a := by
  obtain ⟨_,hh⟩ := ha
  unfold Low
  rw [he,mul_assoc]
  simpa only [zero_mul] using hs.mul hh

lemma pair (hs : Reg δ p x 0) (ha : Poly δ p (t*a)) (hb : Poly δ p (u*b))
    (he : s = x*(t*u)) : Low δ p s (a*b) := by
  apply from_scale hs _ he
  rw [mul_mul_mul_comm t u a b]
  exact ha.mul hb

end Low

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
