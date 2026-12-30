module

public import Heat.Flows.ExponentialSplit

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

/-- Numerators at most quadratic and their improvement when the
denominator has zero slope. -/
structure Small (P : Model K) (X y : K) : Prop where
  base : P.T y = 0
  three : P.δ (P.δ (P.δ y)) = 0
  flat : P.δ X = 0 → P.δ (P.δ y) = 0

/-- Numerators at most cubic. -/
structure Bound (P : Model K) (X y : K) : Prop where
  base : P.T y = 0
  four : P.δ (P.δ (P.δ (P.δ y))) = 0
  flat : P.δ X = 0 → P.δ (P.δ (P.δ y)) = 0

variable {P : Model K} {X Y Z a b c d f g x y z : K}

lemma Line.minus (ha : Line P a) (hb : Line P b) : Line P (a-b) :=
  ⟨by rw [map_sub,ha.base,hb.base,sub_zero],by rw [map_sub,map_sub,ha.two,hb.two,sub_zero]⟩

lemma Line.scale (ha : Line P a) (hb : P.T b = 0) (hd : P.δ b = 0) : Line P (b*a) :=
  ⟨by simp [Derivation.leibniz,ha.base,hb],by simp [Derivation.leibniz,ha.two,hd]⟩

lemma Line.product (hx : Line P X) (ha : Line P a) : Small P X (X*a) := by
  refine ⟨by simp [Derivation.leibniz,hx.base,ha.base],?_,?_⟩
  · simp [Derivation.leibniz,smul_eq_mul,hx.two,ha.two]
  intro he
  simp [Derivation.leibniz,he,ha.two]

lemma Bound.scale (ha : Bound P X a) (hb : P.T b = 0) (hd : P.δ b = 0) :
    Bound P X (b*a) := by
  refine ⟨by simp [Derivation.leibniz,ha.base,hb],?_,?_⟩
  · simp [Derivation.leibniz,smul_eq_mul,ha.four,hd]
  intro he
  simp [Derivation.leibniz,smul_eq_mul,ha.flat he,hd]

lemma Bound.sub (ha : Bound P X a) (hb : Bound P X b) :
    Bound P X (a-b) := by
  refine ⟨by rw [map_sub,ha.base,hb.base,sub_zero],?_,?_⟩
  · simp [ha.four,hb.four]
  intro he
  simp [ha.flat he,hb.flat he]

end Proportion
end Shear
end Moving
end Heat.Flows
