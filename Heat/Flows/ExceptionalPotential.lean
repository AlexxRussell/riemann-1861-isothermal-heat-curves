module

public import Heat.Flows.ExceptionalFunctions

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
def Measured (S : Frame K) (x : K) : Prop :=
  ∃ a b c d, Linear S a ∧ Linear S b ∧ Linear S c ∧ Linear S d ∧
    pot S x = x^3*(a-x^4*b-(v S x+2*u S x)*c-2*u S x*d)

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

lemma measured {y t : K} (s : Solution S x y t) (he : E₀ y ≠ 0) :
    Measured S x := by
  let a := (E₀ y/x)⁻¹
  have ha : Coeff S a := (h.slope s.left).inv
  refine ⟨_,_,_,_,s.right.scale ha,(h.ld (h.ld s.left)).scale ha,
    (h.ld s.left).scale ha,(h.ld (h.le s.left)).scale ha,?_⟩
  have hi := s.relation
  have hab : a = x/E₀ y := by simp [a]
  rw [hab]
  apply mul_left_cancel₀ he
  have H (b : K) : E₀ y*(x/E₀ y*b) = x*b := by field_simp
  have hh (b c : K) : E₀ y*(c*(x/E₀ y*b)) = c*(x*b) := by
    rw [mul_left_comm,H]
  rw [mul_left_comm (E₀ y) (x^3),mul_sub (E₀ y),mul_sub (E₀ y),mul_sub (E₀ y),
    H,hh,hh,hh]
  linear_combination -hi

omit [CharZero K] in
lemma first_order {y t : K} (s : Solution S x y t) :
    x^3*(t-x^4*D₀ (D₀ y)-(v₀+2*u₀)*D₀ y-2*u₀*D₀ (E₀ y)) =
      pot S x*(E₀ y/x) := by
  have hn := h.nz
  apply mul_left_cancel₀ hn
  rw [←mul_assoc,show x*x^3 = x^4 by ring,mul_left_comm x (pot S x),show x*(E₀ y/x) = E₀ y by field_simp]
  linear_combination s.relation

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
