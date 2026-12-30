module

public import Heat.Flows.ExceptionalWronskian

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
/-- The determinant of two independent snapshots gives a first-order
Euler equation for the normal velocity. -/
structure Pencil (S : Frame K) (x X Y Z : K) : Prop where
  X_line : Linear S X
  Y_line : Linear S Y
  Z_line : Linear S Z
  nz : X ≠ 0
  flat : E S X = 0 → E S Y = 0
  integrated : E S (X^2*u S x)-2*(X^2*u S x) = X*(Z-x^4*Y)-p S x*x^3*X^2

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

lemma reduce {y z t w : K} (s : Solution S x y t) (f : Solution S x z w)
    (hi : S.R y*S.D z ≠ S.R z*S.D y) :
    Measured S x ∧ ∃ X Y Z, Pencil S x X Y Z := by
  have hn := h.determinant hi
  have hy := h.slope s.left
  have hz := h.slope f.left
  constructor
  · by_cases he : E₀ y = 0
    · exact h.measured f (fun hf => hn (by rw [he,hf]; ring))
    · exact h.measured s he
  refine ⟨_,_,_,((h.ld s.left).scale hz).sub ((h.ld f.left).scale hy),
    ((h.ld (h.ld s.left)).scale hz).sub ((h.ld (h.ld f.left)).scale hy),
    (s.right.scale hz).sub (f.right.scale hy),hn,?_,h.integration (h.auxiliary s f)⟩
  intro he
  rw [h.wronskian s.left f.left,he,map_zero]

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
