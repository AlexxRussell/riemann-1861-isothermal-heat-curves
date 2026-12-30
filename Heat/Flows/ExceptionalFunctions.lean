module

public import Heat.Flows.ExceptionalCoefficient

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

lemma cp : Coeff S p₀ := ⟨h.tp,h.ep⟩

lemma dc {c : K} (hc : Coeff S c) : Coeff S (D₀ c) :=
  ⟨h.td hc.basic,by rw [h.commute hc.basic,hc.fixed,map_zero]⟩

lemma slope {y : K} (hy : Linear S y) : Coeff S (E₀ y/x) := by
  constructor
  · simp [Derivation.leibniz_div,h.tx,h.te hy.basic]
  · rw [Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,hy.twice,h.ex]
    ring

lemma line {y : K} (hy : Linear S y) : ∃ a b, Coeff S a ∧ Coeff S b ∧ y = a+x*b := by
  refine ⟨y-E₀ y,E₀ y/x,⟨?_,?_⟩,h.slope hy,?_⟩
  · rw [map_sub,hy.basic,h.te hy.basic,sub_zero]
  · rw [map_sub,hy.twice,sub_self]
  · have hn := h.nz
    field_simp
    ring

omit [CharZero K] in
lemma le {y : K} (hy : Linear S y) : Linear S (E₀ y) :=
  ⟨h.te hy.basic,by simp only [hy.twice]⟩

lemma ld {y : K} (hy : Linear S y) : Linear S (D₀ y) :=
  ⟨h.td hy.basic,by rw [h.commute hy.basic,h.commute (h.te hy.basic),hy.twice]⟩

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
