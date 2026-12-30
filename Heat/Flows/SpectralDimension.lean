module

public import Heat.Flows.SpectralDual

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

variable {N M : Space} {d a : P} {x y : Vec}


lemma dim_free (d : P) : finrank ℝ (LinearMap.ker (action d 0)) = d.natDegree := by
  have h : action d 0 = 0 := by
    apply LinearMap.ext
    intro x
    exact (action_eq _ _).trans (zero_smul P x)
  rw [h,LinearMap.ker_zero,finrank_top,dim]

namespace Frame
variable (s : Frame N)

lemma dimension (hd : d ≠ 0) (h : s.divisor ∣ d) :
    finrank ℝ (Null N d) = s.torsion + s.free * d.natDegree := by
  let _ := finite hd
  rw [(s.dual d).finrank_eq,finrank_pi_fintype]
  have hh (i : Fin 4) :
      finrank ℝ (LinearMap.ker (action d (s.a i))) =
        (s.a i).natDegree + if s.a i = 0 then d.natDegree else 0 := by
    by_cases hz : s.a i = 0
    · rw [hz,dim_free,natDegree_zero,zero_add,ite_eq_left rfl]
    rw [ite_eq_right hz,add_zero]
    exact dim_kernel hd ((s.factor i hz).trans h)
  simp_rw [hh]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  rfl

theorem invariant (t : Frame M)
    (h : ∀ d : P, d ≠ 0 → finrank ℝ (Null N d) = finrank ℝ (Null M d)) :
    s.free = t.free ∧ s.torsion = t.torsion := by
  let b := s.divisor * t.divisor
  have hb : b ≠ 0 := mul_ne_zero s.nonzero t.nonzero
  have hl : s.divisor ∣ b := dvd_mul_right _ _
  have hr : t.divisor ∣ b := dvd_mul_left _ _
  have h₀ := h b hb
  have h₁ := h (b * X) (mul_ne_zero hb X_ne_zero)
  rw [s.dimension hb hl,t.dimension hb hr] at h₀
  rw [s.dimension (mul_ne_zero hb X_ne_zero) (dvd_mul_of_dvd_left hl _),
    t.dimension (mul_ne_zero hb X_ne_zero) (dvd_mul_of_dvd_left hr _),
    natDegree_mul hb X_ne_zero,natDegree_X,mul_add,mul_add,mul_one,mul_one] at h₁
  have he : s.free = t.free := by omega
  rw [he] at h₀
  exact ⟨he,Nat.add_right_cancel h₀⟩

end Frame

end Spectral
end Heat.Flows
