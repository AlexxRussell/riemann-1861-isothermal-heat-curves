module

public import Heat.Helmholtz.RankOneSystem

@[expose] public section

/-! For a fixed rank-one normal, differentiating the characteristic
equation shows that the second derivatives of any two completions
are proportional by a real constant, even at different eigenvalues. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Singular

open Bivariate


variable {p : Labels} {s : Data p} {f g : germs p} {μ ν ρ σ : ℝ}

namespace Solution

lemma characteristic_x (h : Solution s μ ν ρ f) :
    s.coeff * X (X (X f)) + X s.coeff * X (X f) =
      scalar p (μ-ν) * s.slope * X (X f) + scalar p (μ-ρ) * X s.slope * X f := by
  have hh := congrArg (diff e₁) h.characteristic
  simp only [diff_add,diff_mul,diff_scalar,zero_mul,zero_add] at hh
  rw [show diff e₁ (Y f) = s.slope*X (X f) from h.xy] at hh
  simp only [scalar_sub] at hh ⊢
  linear_combination hh

lemma coeff_ne (h : Solution s μ ν ρ f) (hu : IsUnit (X (X f)))
    (hy : Y f ≠ 0) (hd : μ ≠ ν) (he : ρ ≠ ν) (hc : X s.slope = 0) : s.coeff ≠ 0 := by
  intro hz
  have h₁ := h.characteristic_x
  rw [hz,hc,show X (0 : germs p) = 0 from diff_zero _] at h₁
  have hs : s.slope = 0 := by
    apply hu.mul_left_cancel
    rw [mul_zero]
    apply scalar_cancel (sub_ne_zero.mpr hd)
    linear_combination -h₁
  have h₂ := h.characteristic
  rw [hz,hs] at h₂
  apply hy
  apply scalar_cancel (sub_ne_zero.mpr he)
  linear_combination -h₂

lemma multiplier (hf : Solution s μ ν ρ f) (hg : Solution s μ ν σ g)
    (hu : IsUnit (X (X f))) (hy : Y f ≠ 0) (hd : μ ≠ ν) (he : ρ ≠ ν)
    (hc : X s.slope = 0) : ∃ t : ℝ, X (X g) = scalar p t * X (X f) := by
  have hx := hf.characteristic_x
  have hz := hg.characteristic_x
  rw [hc] at hx hz
  have hw : X (X f)*X (X (X g)) = X (X g)*X (X (X f)) := by
    apply sub_eq_zero.mp
    apply analytic_cancel (hf.coeff_ne hu hy hd he hc)
    linear_combination X (X f)*hz - X (X g)*hx
  have hu0 := hu
  obtain ⟨u,hu'⟩ := hu0
  let v := (↑u⁻¹ : germs p) * X (X g)
  have hv : X (X g) = v*X (X f) := by
    rw [← hu']
    unfold v
    rw [mul_right_comm,Units.inv_mul,one_mul]
  have dx : X v = 0 := by
    have hh := congrArg (diff e₁) hv
    rw [diff_mul] at hh
    apply hu.mul_left_cancel
    apply hu.mul_left_cancel
    conv at hw => rhs; rw [hv]
    linear_combination hw - X (X f)*hh
  have dy : Y v = 0 := by
    have hh := congrArg (diff e₂) hv
    have h₀ := congrArg (diff e₁) hv
    rw [diff_mul] at hh h₀
    change Y (X (X g)) = Y v*X (X f) + v*Y (X (X f)) at hh
    rw [hf.yxx,hg.yxx] at hh
    apply hu.mul_left_cancel
    linear_combination -hh + s.slope*h₀ + (s.slope*X (X f))*dx + (X s.slope)*hv
  obtain ⟨t,ht⟩ := Bivariate.constant v dx dy
  exact ⟨t,by rw [hv,ht]⟩

theorem span (hf : Solution s μ ν ρ f) (hg : Solution s μ ν σ g)
    (hu : IsUnit (X (X f))) (hy : Y f ≠ 0) (hd : μ ≠ ν) (he : ρ ≠ ν)
    (hc : X s.slope = 0) :
    ∃ a b k t : ℝ, g = scalar p a*label p 0 + scalar p b*label p 1 + scalar p k +
      scalar p t*f := by
  obtain ⟨t,ht⟩ := hf.multiplier hg hu hy hd he hc
  have hxy : X (Y g) = scalar p t*X (Y f) := by rw [hg.xy,hf.xy,ht]; ring
  have hyy : Y (Y g) = scalar p t*Y (Y f) := by rw [hg.yy,hf.yy,hxy]; ring
  have h₀ (v w : Labels) (h : diff v (diff w g) = scalar p t*diff v (diff w f)) :
      diff v (diff w (g-scalar p t*f)) = 0 := by simp [h]
  obtain ⟨a,b,k,hk⟩ := Bivariate.plane (g-scalar p t*f) (h₀ _ _ ht)
    (h₀ _ _ hxy) (h₀ _ _ hyy)
  exact ⟨a,b,k,t,sub_eq_iff_eq_add.mp hk⟩

end Solution

end Singular

end Heat.Helmholtz.Fiber
