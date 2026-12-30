module

public import Heat.Flows.UnitNormalHeat

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

namespace Patch
variable {U : Patch K} {x y : K} [CharZero K]

namespace Parallel
variable (h : U.Parallel)
include h

lemma dr : U.D (U.R U.H) = 0 := by
  have he : U.R (U.D U.H) - U.D (U.R U.H) = -2*U.frame.β*U.T U.H := h.brackets.rd _
  simpa only [h.dh,h.th,map_zero,mul_zero,zero_sub,neg_eq_zero] using he

lemma drift (he : U.D (U.A/U.H) = 0) : U.D U.p = 0 := by
  rw [h.side_scale,div_eq_zero_iff] at he
  have h₁ := he.resolve_right h.nzH
  have h₂ : U.D U.f = 0 := by rw [h.hf,h.side_scale,h.dr,zero_div]
  have h₃ : U.D U.O = 0 := by rw [O,d_sq,h.dh,mul_zero]
  rw [A,map_add,h₂,add_zero,Derivation.leibniz,h₃,smul_zero,add_zero,smul_eq_mul] at h₁
  exact (mul_eq_zero.mp h₁).resolve_left h.nzO

theorem parallel_drift (h₀ : ∀ a b : K, a^2+b^2 = 0 → a = 0 ∧ b = 0)
    (hx : basicMode U x) (hy : basicMode U y)
    (hj : U.R x*U.D y-U.R y*U.D x ≠ 0) :
    ∃ v : K, U.P.grad U.p = v • U.P.grad U.r := by
  have tp : U.T U.p = 0 := by rw [tangent,h.basicp,mul_zero]
  refine ⟨h.frameBase.R U.p * (U.H⁻¹*U.O),?_⟩
  rw [h.gradient tp,h.drift (h.mean h₀ hx hy hj),zero_smul,add_zero,unit]
  change h.frameBase.R U.p • (U.H⁻¹ • (U.O • U.P.grad U.r)) = _
  rw [smul_smul U.H⁻¹,smul_smul]

end Parallel
end Patch

end Moving
end Heat.Flows
