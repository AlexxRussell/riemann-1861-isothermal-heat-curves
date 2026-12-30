module

public import Heat.Flows.AdaptedConstant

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

/-- The first three heat jets of two independent snapshots. -/
structure Jets (U : Space K) (S : Frame K) (x z : K) : Prop where
  x₀ : S.T x = 0
  x₁ : S.T (U.lap x) = 0
  x₂ : S.T (U.lap (U.lap x)) = 0
  z₀ : S.T z = 0
  z₁ : S.T (U.lap z) = 0
  z₂ : S.T (U.lap (U.lap z)) = 0
  independent : S.R x*S.D z ≠ S.R z*S.D x

variable [CharZero K]

namespace Bundle
variable {U : Space K} {E : Triad K} {S : Frame K}
  {a u A B Q C y H J : K} (h : Bundle U E S a u A B Q C y H J)
include h

local notation "L" => adapted U E S a u A B Q C y H J

lemma fixed {x z t : K} (hx : Jets U S x z)
    (ht : t^2*(1+(L).s^2) = 1) :
    A ≠ 0 ∧ Fixed U S.T (axis E y (offset S u A B)) := by
  have hd := h.leaf.direction ht (h.independent hx.x₀ hx.z₀ hx.independent)
    (h.fibre_iff.mpr hx.x₀) (h.fibre_iff.mpr hx.x₁) (h.fibre_iff.mpr hx.x₂)
    (h.fibre_iff.mpr hx.z₀) (h.fibre_iff.mpr hx.z₁) (h.fibre_iff.mpr hx.z₂)
  have hn := Principal.Adapted.nz ht
  have hz : S.T t = 0 := h.fibre_iff.mp (h.leaf.zt ht)
  constructor
  · intro he
    exact hd.1 (by rw [h.slope,he]; simp)
  have hu := hd.2.1
  rw [h.turn_axis] at hu
  refine fixed_of_constant (div_ne_zero hn h.nz)
    (by simp [Derivation.leibniz_div,hz,h.tj]) hu ?_
  intro f hf
  have he : U.grad f = 0 := funext hf
  rw [← h.coord.T,U.walk_apply,he,dotProduct_zero]

end Bundle

end Shear
end Moving
end Heat.Flows
