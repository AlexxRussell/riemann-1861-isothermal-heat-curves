module

public import Heat.Flows.ShearBracket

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

lemma Affine.rc :
    S.R (fibre S c) = (2*S.B*c-drift S a-rate S a u)*fibre S c := by
  have he := H.bracket c
  rw [H.riccati h.value] at he
  simp only [Derivation.leibniz,map_sub,smul_eq_mul,H.rates.1,
    H.fibre_zero.mpr H.basic.tB] at he
  linear_combination -he

lemma Affine.rl :
    S.R l = -rate S a u*l-S.B*fibre S c+2*u := by
  have he := H.bracket (fibre S c)
  rw [H.rc h,h.change H.norm_ne] at he
  simp only [Derivation.leibniz,map_sub,smul_eq_mul,map_neg,d_two,H.rates.1,H.rates.2,
    H.fibre_zero.mpr H.basic.tB,h.change H.norm_ne,H.rc h] at he
  apply mul_left_cancel₀ h.varying
  linear_combination he/2

lemma Affine.slope_ne : u ≠ 0 := by
  intro hu
  have hh := H.derivatives_norm.1
  rw [hu,zero_pow (by decide : 2 ≠ 0),neg_zero,mul_zero,h.third] at hh
  have hv : l = 0 ∨ v = 0 := by
    by_cases hl : l = 0
    · exact Or.inl hl
    exact Or.inr ((mul_eq_zero.mp hh).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) H.norm_ne) (pow_ne_zero _ hl)))
  have hn : fibre S (fibre S (norm S)) = 0 := by
    rw [H.norm_eq,hu]
    have hb := H.basic
    simp [eval,Derivation.leibniz,H.unit,H.fibre_zero.mpr hb.tM,H.fibre_zero.mpr hb.tL,
      H.fibre_zero.mpr H.base]
  have hl : l = 0 := by
    rcases hv with h₀|h₀
    · exact h₀
    rw [h.second,h₀,mul_zero,add_zero] at hn
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hn).resolve_left
      (mul_ne_zero (two_ne_zero : (2:K) ≠ 0) H.norm_ne))
  have ht := H.rl h
  rw [hl,hu,map_zero,mul_zero,mul_zero,add_zero,zero_sub] at ht
  exact mul_ne_zero H.nonnormal h.varying (neg_eq_zero.mp ht.symm)

end Shear
end Moving
end Heat.Flows
