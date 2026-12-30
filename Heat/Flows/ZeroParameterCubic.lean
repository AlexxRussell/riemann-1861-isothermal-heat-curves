module

public import Heat.Flows.ZeroParameterCompatibility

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


namespace Proportion

open TranslationODE


namespace Vanishing
variable {P : Model K} {X Y Z a b c d f g x y z : K}

variable [CharZero K]

lemma coefficients (h : Equations P) (hi : P.i = P.j) (hf : P.F = 0)
    (ha : P.δ a = 0) (hb : P.δ b = 0) (hc : P.δ c = 0) (hd : P.δ d = 0)
    (he : P.j^2*a+P.j^3*b+P.j^4*c+P.j^5*d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hnat (k : ℕ) [k.AtLeastTwo] : P.δ (OfNat.ofNat k : K) = 0 := P.δ.map_natCast k
  have hn := h.nz
  have hu : P.j⁻¹^3*a+P.j⁻¹^2*b+P.j⁻¹*c+d = 0 := by
    field_simp
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination he
  have h₁ := congrArg P.δ hu
  simp only [map_add,cubed,d_sq,Derivation.leibniz,smul_eq_mul,ha,hb,hc,hd,
    reciprocal h hi hf,map_zero,mul_zero,add_zero,zero_add] at h₁
  have hh : 6*P.j⁻¹^2*a+4*P.j⁻¹*b+2*c = 0 := by linear_combination h₁
  have h₂ := congrArg P.δ hh
  simp only [map_add,d_sq,Derivation.leibniz,smul_eq_mul,ha,hb,hc,
    reciprocal h hi hf,map_zero,hnat,mul_zero,add_zero,zero_add] at h₂
  obtain ⟨u,v⟩ := separate h hi hf
    (show P.δ (8*b) = 0 by simp [Derivation.leibniz,hnat,hb])
    (show P.δ (24*a) = 0 by simp [Derivation.leibniz,hnat,ha]) (by linear_combination h₂)
  have za : a = 0 := by linear_combination v/24
  have zb : b = 0 := by linear_combination u/8
  rw [za,zb] at hu hh
  have zc : c = 0 := by linear_combination hh/2
  exact ⟨za,zb,zc,by rw [zc] at hu; linear_combination hu⟩

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
