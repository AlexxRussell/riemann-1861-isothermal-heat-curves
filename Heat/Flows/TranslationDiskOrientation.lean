module

public import Heat.Flows.TranslationDiskAffine
public import Heat.Flows.TranslationDiskMotion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz Transnormal.Translation Transnormal.Translation.Conformal
open Quadratic Bivariate Heat.Weighted
open scoped ContDiff
namespace Disk

variable {p x : Point} {q : Labels} {ρ : ℝ} {z : ℂ} {f g : Scalar} {j h : ℂ → ℂ}

open Spatial
variable {a b : Scalar} {k d : ℝ}

lemma orientation (m v : ℂ) (c : ℝ) (hm : m ≠ 0) :
    ∃ R : Motion, (∀ x, Heat.Weighted.Z (R.act x) = Heat.Weighted.Z x) ∧
      ∀ x, (m * plane (R.act x) + v)*Complex.exp (-((c:ℂ)*Complex.I)) =
        (‖m‖:ℂ)*plane x := by
  let u := (‖m‖:ℂ)*Complex.exp ((c:ℂ)*Complex.I)/m
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.ofReal_im]
    simp [hm]
  obtain ⟨R,he,hZ⟩ := motion u (-v/m) hu
  refine ⟨R,hZ,fun x => ?_⟩
  rw [he,Complex.exp_neg]
  unfold u
  field_simp
  ring

lemma norm_plane (x : Point) : ‖plane x‖ = Heat.Weighted.r x := by
  rw [Complex.norm_def,Complex.normSq_apply,plane_re,plane_im]
  simp [Heat.Weighted.r,sq]

lemma polar_values {l : ℝ} (hl : 0 < l)
    (he : Complex.exp z = (l:ℂ)*plane x) :
    0 < Heat.Weighted.r x ∧ z.re = log l + log (Heat.Weighted.r x) ∧
      Heat.Weighted.r x * cos z.im = x 0 ∧ Heat.Weighted.r x * sin z.im = x 1 := by
  have hn := congrArg norm he
  rw [Complex.norm_exp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,
    norm_plane] at hn
  have hr : 0 < Heat.Weighted.r x :=
    pos_of_mul_pos_right (hn ▸ exp_pos z.re) hl.le
  refine ⟨hr,?_,?_,?_⟩
  · rw [← Real.log_mul hl.ne' hr.ne',← hn,Real.log_exp]
  · have ht := congrArg Complex.re he
    rw [Complex.exp_re,hn,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,plane_re,mul_assoc] at ht
    exact mul_left_cancel₀ hl.ne' ht
  have ht := congrArg Complex.im he
  rw [Complex.exp_im,hn,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,plane_im,mul_assoc] at ht
  exact mul_left_cancel₀ hl.ne' ht

end Disk
end TranslationODE
end Heat.Flows
