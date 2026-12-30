module

public import Heat.Flows.ShearEquation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


variable {S : Frame K}

namespace Shear
variable [CharZero K]

omit [CharZero K] in
lemma affine_zero {a b : K} (h : Basic S) (ha : S.T a = 0) (hb : S.T b = 0)
    (he : a*S.z+b = 0) : a = 0 ∧ b = 0 := by
  have hh := congrArg S.T he
  simp only [map_add,Derivation.leibniz,smul_eq_mul,ha,hb,mul_zero,add_zero,map_zero] at hh
  have hz := (mul_eq_zero.mp hh).resolve_right h.varying
  exact ⟨hz,by simpa only [hz,zero_mul,zero_add] using he⟩

/-- The apparent affine exception is the simultaneous vanishing
of all three basic coefficients. Otherwise the shear entry is
affine in the reciprocal of the varying Gram entry. -/
theorem Data.dichotomy (H : Data S) :
    (leading S = 0 ∧ middle S = 0 ∧ last S = 0) ∨
      (leading S ≠ 0 ∧ ∃ a b : K, S.T a = 0 ∧ S.T b = 0 ∧ S.x = a + b/S.z) := by
  obtain ⟨ht,hm,hl⟩ := H.coefficients
  have he := H.equation
  by_cases hv : leading S = 0
  · rw [hv,zero_mul,zero_add] at he
    exact Or.inl ⟨hv,affine_zero H.basic hm hl he⟩
  refine Or.inr ⟨hv,-middle S/leading S,-last S/leading S,?_,?_,?_⟩
  · simp [Derivation.leibniz_div,ht,hm]
  · simp [Derivation.leibniz_div,ht,hl]
  have hz := H.basic.nz
  field_simp
  linear_combination he

end Shear
end Moving
end Heat.Flows
