module

public import Heat.Flows.ShearResultantIntegral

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


namespace Exceptional

namespace Geometry.Obstruction
open EulerRoot

/-- The graph of polynomial evaluation on the two coordinate values. -/
def graph (δ : Derivation ℤ K K) (x r : K) : Subring (K × K) where
  carrier := {p | Value δ δ x r p.1 p.2}
  add_mem' := fun ha hb => Value.add ha hb
  mul_mem' := fun ha hb => Value.mul ha hb
  neg_mem' := fun ha => Value.neg ha
  zero_mem' := Value.zero
  one_mem' := Value.one

lemma transport {δ : Derivation ℤ K K} {x r s z t w : K}
    (hs : Value δ δ x r s t) (hz : Value δ δ x r z w) :
    Value δ δ x r (result s z) (result t w) := by
  let A := graph δ x r
  let a : A := ⟨(s,t),hs⟩
  let b : A := ⟨(z,w),hz⟩
  let f := (RingHom.fst K K).comp A.subtype
  let g := (RingHom.snd K K).comp A.subtype
  have he : Value δ δ x r (f (result a b)) (g (result a b)) := (result a b).property
  rw [map_result,map_result] at he
  exact he

theorem no_common [CharZero K] (E T : Derivation ℤ K K)
    {s z a w : K} (hs : E s = s) (ht : T s = 0) (hn : z ≠ 0) (hd : T z ≠ 0)
    (hf : F s z a w = 0) (hp : P s z a w = 0) (hu : U s z a w = 0) : False := by
  let δ := (z/T z) • T
  have hz : δ z = z := div_mul_cancel₀ _ hd
  have hδ : δ s = 0 := by change z/T z*T s = 0; rw [ht,mul_zero]
  have hv : Value δ δ z 1 (result s z) (result s 1) :=
    transport (.constant hδ hδ) .variable_x
  have h₁ := hv.vanish hz hn (common hf hp hu)
  apply specialized (R := K)
  by_cases he : s = 0
  · rwa [he] at h₁
  have hw : Value E E s 0 (result s 1) (result 0 1) :=
    transport .variable_x .one
  exact hw.vanish hs he h₁

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
