module

public import Heat.Flows.EulerPolePotential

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
namespace Pole
variable {S : Frame K} {x r a : K} {m : ℕ} [CharZero K]
  (H : Pole S x r m a)
include H

local notation "u₀" => u S x
local notation "v₀" => v S x
local notation "N₀" => N S x
local notation "G₀" => G S x
local notation "J₀" => J S x
local notation "E₀" => E S
local notation "D₀" => D S
local notation "p₀" => p S x

local notation "b₀" => (-(m : K)*r*a)

lemma balance :
    (4*(m : K)+2)*m*(3*m+2)*r^3*a^3/4 = 0 := by
  obtain ⟨_,hj⟩ := H.potential
  have h₁ := H.curvature.normal H.hyp H.fixed H.velocity H.pos
  have h₂ := (((H.drift.scale Lead.two).sub
    ((H.velocity.scale Lead.four).up H.fixed (Nat.lt_succ_self _))).mul
      H.curvature).weight (show m+(m+1+(m+1)+1) = m+1+(m+1+(m+1)) by omega)
  have h₃ := (hj.normal H.hyp H.fixed H.velocity H.pos).up H.fixed
    (show m+(m+(m+1)+1) < m+(m+1+(m+1)+1) by omega)
  have h₄ := ((H.drift.sub (H.velocity.transverse H.hyp H.fixed)).mul hj).up H.fixed
    (show m+1+(m+(m+1)) < m+(m+1+(m+1)+1) by omega)
  have hi := (((h₁.add h₂).sub h₃).sub h₄).vanish H.hyp H.hyp.compatibility
  push_cast at hi
  linear_combination hi

lemma eliminated (hn : r ≠ 0) : a = 0 := by
  by_contra ha
  have h₁ : (4*(m : K)+2) ≠ 0 := by
    exact_mod_cast (show 4*m+2 ≠ 0 by omega)
  have h₂ : (3*(m : K)+2) ≠ 0 := by
    exact_mod_cast (show 3*m+2 ≠ 0 by omega)
  have hm : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr H.pos.ne'
  exact (div_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ hm) h₂) (pow_ne_zero 3 hn))
    (pow_ne_zero 3 ha)) (show (4 : K) ≠ 0 by norm_num)) H.balance

end Pole

end Exceptional
end Shear
end Moving
end Heat.Flows
