module

public import Heat.Flows.ExceptionalCommutator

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
/-- Functions affine along the transverse coordinate. -/
structure Linear (S : Frame K) (y : K) : Prop where
  basic : S.T y = 0
  twice : E S (E S y) = E S y

def pot (S : Frame K) (x : K) :=
  N S x (u S x)+v S x*u S x-(u S x)^2-J S x

structure Solution (S : Frame K) (x y t : K) : Prop where
  left : Linear S y
  right : Linear S t
  relation : x^4*t = x^4*(x^4*D S (D S y)+(v S x+2*u S x)*D S y+
                2*u S x*D S (E S y))+pot S x*E S y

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

lemma snapshot {U : Space K} {A : Triad K} (c : Coordinates U A S) (k : Scales U A S)
    {y : K} (ht : S.T y = 0) (hy : S.T (U.lap y) = 0)
    (hz : S.T (U.lap (U.lap y)) = 0) : Solution S x y (U.lap y) := by
  obtain ⟨he,hi⟩ := h.lap_first c k ht hy
  refine ⟨⟨ht,he⟩,⟨hy,(h.lap_first c k hy hz).1⟩,?_⟩
  rw [h.n_second ht he,split _ _ y] at hi
  rw [pot]
  linear_combination hi

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
