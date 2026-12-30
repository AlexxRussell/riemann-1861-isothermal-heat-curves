module

public import Heat.Flows.FocalRoots

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

variable {w m n g e : K}

/-- A parallel principal factor. The zero root corresponds to the
constant factor 1. -/
structure Factor (P : Base K) (a t : K) : Prop where
  nz : t ≠ 0
  rt : P.R t = a*t
  tt : P.T t = 0
  affine : P.R t = 1 ∨ P.R t = 0

lemma factor (hr : P.R a = -a^2) (ht : P.T a = 0) : ∃ t, Factor P a t := by
  by_cases ha : a = 0
  · subst a
    exact ⟨1,one_ne_zero,by rw [zero_mul,Derivation.map_one_eq_zero],P.T.map_one_eq_zero,
      .inr P.R.map_one_eq_zero⟩
  have e : P.R a⁻¹ = 1 := by
    rw [Derivation.leibniz_inv,smul_eq_mul,hr]
    field_simp
  exact ⟨a⁻¹,inv_ne_zero ha,e.trans (mul_inv_cancel₀ ha).symm,
    by rw [Derivation.leibniz_inv,ht,smul_zero],.inl e⟩

namespace Factor
variable (h : Factor P a t)
include h

lemma dr : P.D (P.R t) = 0 := by
  rcases h.affine with he|he <;> rw [he] <;> simp [Derivation.map_one_eq_zero]

lemma rd : P.R (P.D t) = 0 := by rw [P.comm _ h.tt,h.dr]

lemma rlog : P.R (P.D t / t) = P.D a := by
  have he := h.dr
  rw [h.rt,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at he
  rw [Derivation.leibniz_div,h.rd,h.rt,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have := h.nz
  field_simp
  linear_combination -he

lemma tlog : P.T (P.D t / t) = 0 := by
  simp [Derivation.leibniz_div,h.tt,P.preserveD _ h.tt]

lemma unit (ha : a ≠ 0) : P.R t = 1 :=
  h.affine.resolve_right (by rw [h.rt]; exact mul_ne_zero ha h.nz)

lemma varying (ha : P.D a ≠ 0) : P.D t ≠ 0 := by
  intro hz
  have e := h.rlog
  rw [hz,zero_div,map_zero] at e
  exact ha e.symm

end Factor

end Focal
end Heat.Flows
