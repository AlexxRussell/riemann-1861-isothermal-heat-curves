module

public import Heat.Flows.ExceptionalProjection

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

lemma auxiliary {y z t w : K} (s : Solution S x y t) (f : Solution S x z w) :
    (E₀ z/x*D₀ y-E₀ y/x*D₀ z)*(v₀+2*u₀)+
    2*u₀*E₀ (E₀ z/x*D₀ y-E₀ y/x*D₀ z) =
    (E₀ z/x*t-E₀ y/x*w)-x^4*(E₀ z/x*D₀ (D₀ y)-E₀ y/x*D₀ (D₀ z)) := by
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,(h.slope f.left).fixed,
    (h.slope s.left).fixed,h.commute s.left.basic,h.commute f.left.basic]
  apply mul_left_cancel₀ (pow_ne_zero 3 h.nz)
  linear_combination -(E₀ z/x)*h.first_order s+(E₀ y/x)*h.first_order f

lemma integration {X Y Z : K}
    (hi : X*(v₀+2*u₀)+2*u₀*E₀ X = Z-x^4*Y) :
    E₀ (X^2*u₀)-2*(X^2*u₀) = X*(Z-x^4*Y)-p₀*x^3*X^2 := by
  rw [h.transform] at hi
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq]
  linear_combination X*hi

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
