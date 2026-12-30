module

public import Heat.Flows.ShearRiccati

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

variable {a u : K} (H : Affine S a u)
include H

variable {c l v : K} (h : Cubic.Rates (fibre S) (norm S) (product S) c l v)
include h

lemma Affine.rates_ne : l ≠ 0 ∧ v ≠ 0 := by
  have hh := H.derivatives_norm.1
  rw [h.third] at hh
  have hn : 6*norm S*l^2*v ≠ 0 := hh.symm ▸
    mul_ne_zero (by norm_num) (neg_ne_zero.mpr (pow_ne_zero _ (H.slope_ne h)))
  exact ⟨fun hl => hn (by simp [hl]),fun hv => hn (by simp [hv])⟩

lemma Affine.offset_ne : c + fibre S c / l ≠ 0 := by
  have hl := (H.rates_ne h).1
  intro hz
  have hv : fibre S c = -l*c := by
    field_simp at hz
    linear_combination hz
  have hc : c ≠ 0 := by
    intro h₀
    apply H.nonzero
    rw [H.ratio h.value,h₀,zero_mul,zero_mul]
  have ht := congrArg S.R hv
  rw [H.rc h,Derivation.leibniz,map_neg,smul_eq_mul,smul_eq_mul,H.rl h,
    H.riccati h.value,hv] at ht
  apply mul_ne_zero (H.slope_ne h) hc
  linear_combination ht/2

omit H h [CharZero K] in
lemma root {δ : Derivation ℤ K K} {t u : K} (ht : δ t = 1) (hu : δ u = -u^2)
    (hn : u ≠ 0) : δ (t-u⁻¹) = 0 := by
  rw [map_sub,ht,Derivation.leibniz_inv,smul_eq_mul,hu]
  field_simp
  exact sub_self _

end Shear
end Moving
end Heat.Flows
