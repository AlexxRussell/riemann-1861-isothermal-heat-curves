module

public import Heat.Flows.EulerOriginNormal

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
/-- Principal part at the origin. The initial value can contain
a single logarithm, with radial derivative c. -/
structure Initial (S : Frame K) (x : K) (m : ℕ) (a c : K) : Prop where
  hyp : Hyp S x
  measured : Measured S x
  velocity : Lead S x 0 m (u S x) a
  ea : E S a = c
  ec : E S c = 0

namespace Initial
variable {S : Frame K} {x a c : K} {m : ℕ} [CharZero K]
  (H : Initial S x m a c)
include H

local notation "u₀" => u S x
local notation "v₀" => v S x
local notation "N₀" => N S x
local notation "G₀" => G S x
local notation "J₀" => J S x
local notation "E₀" => E S
local notation "D₀" => D S
local notation "p₀" => p S x

local notation "b₀" => (c-((m : K)+4)*a)
local notation "j₀" => (2*a*c-(2*(m : K)+5)*a^2)
local notation "g₀" => (-(3*((m : K)+2)^2*a^2)/4+3*((m : K)+2)*a*c/2-c^2/4)

lemma transverse : Lead S x 0 m (E₀ u₀) (c-m*a) := by
  simpa only [H.ea] using H.velocity.origin_E H.hyp

lemma drift : Lead S x 0 m v₀ b₀ := by
  rw [H.hyp.transform]
  have hx : At S x 0 x 0 := .variable_x
  have hp := Lead.regular (H.hyp.cp.val.mul (hx.pow 3))
  rw [zero_pow (by decide : 3 ≠ 0),mul_zero] at hp
  convert ((hp.lower_part (Nat.zero_le m)).add H.transverse).sub
    (H.velocity.scale Lead.four) using 1
  ring

omit [CharZero K] in
lemma bd : E₀ b₀ = -((m : K)+4)*c := by
  simp only [map_sub,H.ec,Derivation.leibniz,smul_eq_mul,H.ea,map_add,
    Derivation.map_natCast,d_four]
  ring

end Initial

end Exceptional
end Shear
end Moving
end Heat.Flows
