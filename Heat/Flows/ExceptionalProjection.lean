module

public import Heat.Flows.ExceptionalPotential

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
namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

local notation "u₀" => u S x
local notation "v₀" => v S x
local notation "N₀" => N S x
local notation "G₀" => G S x
local notation "J₀" => J S x
local notation "E₀" => E S
local notation "D₀" => D S
local notation "p₀" => p S x

lemma slope_d {y : K} (ht : S.T y = 0) :
    E₀ (D₀ y) = x*D₀ (E₀ y / x) := by
  rw [h.commute ht,Derivation.leibniz_div_const _ _ _ h.dx,smul_eq_mul]
  have hn := h.nz
  field_simp

lemma wronskian {y z : K} (hy : Linear S y) (hz : Linear S z) :
    E₀ (E₀ z/x*D₀ (D₀ y)-E₀ y/x*D₀ (D₀ z)) =
    D₀ (E₀ (E₀ z/x*D₀ y-E₀ y/x*D₀ z)) := by
  let a := E₀ z/x
  let b := E₀ y/x
  have ha : E₀ a = 0 := (h.slope hz).fixed
  have hb : E₀ b = 0 := (h.slope hy).fixed
  change E₀ (a*D₀ (D₀ y)-b*D₀ (D₀ z)) =
    D₀ (E₀ (a*D₀ y-b*D₀ z))
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,ha,hb,mul_zero,add_zero,
    h.commute (h.td hy.basic),h.commute (h.td hz.basic)]
  rw [h.slope_d hy.basic,h.slope_d hz.basic]
  unfold a b
  ring

lemma determinant {y z : K} (hi : S.R y*S.D z ≠ S.R z*S.D y) :
    E₀ z/x*D₀ y-E₀ y/x*D₀ z ≠ 0 := by
  intro he
  apply hi
  rw [d,d,e,e] at he
  have hx := h.nz
  have hh := h.hh
  linear_combination (norm := (field_simp; ring)) -(S.h*x/2)*he

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
