module

public import Heat.Flows.EulerOriginPotential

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

omit [CharZero K] in
lemma jd : E₀ j₀ = 2*c^2-2*(2*(m : K)+5)*a*c := by
  have h₅ : E₀ 5 = 0 := by simpa using (E₀).map_natCast 5
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,map_add,d_sq,d_two,
    Derivation.map_natCast,h₅,H.ea,H.ec]
  ring

lemma gd : E₀ g₀ = -3*((m : K)+2)^2*a*c/2+3*((m : K)+2)*c^2/2 := by
  have h₃ : E₀ 3 = 0 := by simpa using (E₀).map_natCast 3
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,map_add,d_sq,d_two,map_neg,
    Derivation.leibniz_div,d_four,Derivation.map_natCast,h₃,H.ea,H.ec]
  ring

end Initial

end Exceptional
end Shear
end Moving
end Heat.Flows
