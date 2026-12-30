module

public import Heat.Flows.EulerOriginData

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

lemma force : Lead S x 0 (m+m) (pot S x) 0 := by
  obtain ⟨s,t,j,d,hs,ht,hj,hd,hi⟩ := H.measured
  rw [hi]
  have hs' := (H.hyp.eval_line hs 0).sub ((Integral.var.pow 4).mul (H.hyp.eval_line ht 0))
  obtain ⟨_,hs''⟩ := Lead.base hs' m
  obtain ⟨_,hj'⟩ := H.hyp.eval_line hj 0
  obtain ⟨_,hd'⟩ := H.hyp.eval_line hd 0
  have hw := (hs''.sub ((H.drift.add (H.velocity.scale Lead.two)).mul
    (Lead.regular hj'))).sub ((H.velocity.scale Lead.two).mul (Lead.regular hd'))
  have hx : At S x 0 x 0 := .variable_x
  have he := hw.scale (hx.pow 3)
  rw [zero_pow (by decide : 3 ≠ 0),zero_mul] at he
  exact he.lower_part (Nat.le_add_left _ _)

end Initial

end Exceptional
end Shear
end Moving
end Heat.Flows
