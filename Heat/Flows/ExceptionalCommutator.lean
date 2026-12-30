module

public import Heat.Flows.ExceptionalVertical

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

lemma lap_first {U : Space K} {A : Triad K} (c : Coordinates U A S) (k : Scales U A S)
    {y : K} (ht : S.T y = 0) (hy : S.T (U.lap y) = 0) :
    E₀ (E₀ y) = E₀ y ∧
    x^4*U.lap y = N₀ (N₀ y)+(v₀-2*u₀)*N₀ y-J₀*E₀ y := by
  obtain ⟨ha,hb⟩ := Proportion.laplacian c k h.toData ht hy
  have hn := h.hh
  constructor
  · simp only [e,Derivation.leibniz,Derivation.leibniz_div,map_neg,d_two,
      smul_eq_mul,h.dh,show S.D (S.D y) = -((S.Q+S.h)*S.D y) from eq_neg_of_add_eq_zero_left ha]
    field_simp
    ring
  · have ho := h.oh
    have hh : 1/S.O = x^4 := (div_eq_iff ho).mpr (by rw [mul_comm,h.root])
    rw [hb,div_eq_mul_one_div,hh]
    simp only [n,Derivation.leibniz,smul_eq_mul,fourth,h.rx,u,v,J,e,q]
    field_simp
    ring

lemma n_second {y : K} (ht : S.T y = 0) (he : E₀ (E₀ y) = E₀ y) :
    N₀ (N₀ y) = x^8*D₀ (D₀ y)+4*u₀*x^4*D₀ y+2*u₀*x^4*D₀ (E₀ y)+
      (N₀ u₀+u₀^2)*E₀ y := by
  have hn : N₀ (x^4) = 4*u₀*x^4 := by rw [n,fourth,h.rx,u]; ring
  rw [split _ _ y,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hn,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,split _ _ (D₀ y),split _ _ (E₀ y),h.commute ht,he]
  ring

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
