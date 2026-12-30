module

public import Heat.Flows.EulerOriginBalance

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
lemma affine_cubic {δ : Derivation ℤ K K} [CharZero K] {a c A B C : K}
    (ha : δ a = c) (hc : δ c = 0) (hA : δ A = 0) (hB : δ B = 0) (hC : δ C = 0)
    (hn : A ≠ 0) (hi : A*a^3-B*a^2*c+C*a*c^2-c^3 = 0) : c = 0 := by
  have h₃ : δ 3 = 0 := by simpa using δ.map_natCast 3
  have h₆ : δ 6 = 0 := by simpa using δ.map_natCast 6
  have cub (z : K) : δ (z^3) = 3*z^2*δ z := by
    rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq]; ring
  have h₁ := congrArg δ hi
  simp only [map_add,map_sub,map_zero,Derivation.leibniz,smul_eq_mul,cub,d_sq,
    ha,hc,hA,hB,hC] at h₁
  have h₂ : 3*A*a^2*c-2*B*a*c^2+C*c^3 = 0 := by linear_combination h₁
  have h₄ := congrArg δ h₂
  simp only [map_add,map_sub,map_zero,Derivation.leibniz,smul_eq_mul,cub,d_sq,
    ha,hc,hA,hB,hC,h₃,d_two] at h₄
  have h₅ : 6*A*a*c^2-2*B*c^3 = 0 := by linear_combination h₄
  have h₇ := congrArg δ h₅
  simp only [map_sub,map_zero,Derivation.leibniz,smul_eq_mul,cub,d_sq,ha,hc,hA,hB,h₆,d_two] at h₇
  apply eq_zero_of_pow_eq_zero (n := 3)
  apply mul_left_cancel₀ hn
  linear_combination h₇/6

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

theorem eliminated : a = 0 := by
  let A := 6*(m : K)^3+34*(m : K)^2+60*(m : K)+32
  let B := 18*(m : K)^2+68*(m : K)+60
  let C := 11*(m : K)+20
  have ha : A ≠ 0 := by
    unfold A
    exact_mod_cast (show 6*m^3+34*m^2+60*m+32 ≠ 0 by omega)
  have hz (n : ℕ) : E₀ (n : K) = 0 := (E₀).map_natCast n
  have hA : E₀ A = 0 := by
    have hh := hz (6*m^3+34*m^2+60*m+32)
    push_cast at hh
    exact hh
  have hB : E₀ B = 0 := by
    have hh := hz (18*m^2+68*m+60)
    push_cast at hh
    exact hh
  have hC : E₀ C = 0 := by
    have hh := hz (11*m+20)
    push_cast at hh
    exact hh
  have hi := H.balance
  change A*a^3-B*a^2*c+C*a*c^2-c^3 = 0 at hi
  have hc := affine_cubic (δ := E₀) H.ea H.ec hA hB hC ha hi
  rw [hc] at hi
  simp only [mul_zero,sub_zero,add_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0)] at hi
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hi).resolve_left ha)

end Initial

end Exceptional
end Shear
end Moving
end Heat.Flows
