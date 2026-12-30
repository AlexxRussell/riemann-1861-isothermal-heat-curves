module

public import Heat.Flows.ShearDerivative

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
lemma expansion (R : Derivation ℤ K K) (t m u h c₀ c₁ c₂ c₃ : K)
    (ht : R t = (m+2*u*t)*t) :
    (h+6*u*t)*eval t c₀ c₁ c₂ c₃ - R (eval t c₀ c₁ c₂ c₃) =
      eval t (h*c₀-R c₀) ((h-m)*c₁+6*u*c₀-R c₁)
        ((h-2*m)*c₂+4*u*c₁-R c₂) ((h-3*m)*c₃+2*u*c₂-R c₃) := by
  simp only [eval,map_add,Derivation.leibniz,smul_eq_mul,ht]
  ring

omit [CharZero K] in
lemma times_constant {δ : Derivation ℤ K K} {c w : K} (hc : δ c = 0)
    (hn : c ≠ 0) (hw : Cubic δ (c*w)) : Cubic δ w := by
  have hm (x : K) : δ (c*x) = c*δ x := by
    rw [Derivation.leibniz,smul_eq_mul,hc,smul_zero,add_zero]
  unfold Cubic at *
  simp only [hm] at hw
  exact (mul_eq_zero.mp hw).resolve_left hn

variable {a u : K} (H : Affine S a u)
include H

lemma Affine.derivatives_product : Cubic (fibre S) (product S) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := H.w_basic
  rw [H.product_eq]
  exact (derivatives H.unit (H.fibre_zero.mpr h₀) (H.fibre_zero.mpr h₁)
    (H.fibre_zero.mpr h₂) (H.fibre_zero.mpr h₃)).2.2.2

lemma Affine.derivatives_norm :
    fibre S (fibre S (fibre S (norm S))) = 6*(-u^2) ∧ Cubic (fibre S) (norm S) := by
  rw [H.norm_eq]
  have h := H.basic
  exact (derivatives H.unit (H.fibre_zero.mpr h.tM)
    (H.fibre_zero.mpr (by simp [h.tL,H.base]))
    (H.fibre_zero.mpr (by simp [Derivation.leibniz,H.base,H.slope,d_two]))
    (H.fibre_zero.mpr (by simp [H.slope]))).2.2

end Shear
end Moving
end Heat.Flows
