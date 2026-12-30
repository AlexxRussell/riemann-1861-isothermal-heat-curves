module

public import Heat.Flows.TranslationPlaneGlobal
public import Heat.Flows.ConformalPrimitive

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

def base := pair Heat.Weighted.X Polar.second

def sectionAt (p : Point) (q : Labels) : Point := ![q 0,q 1,p 2]

abbrev disk (p : Point) (ρ : ℝ) := Metric.ball (plane p) ρ

lemma section_analytic (p : Point) (q : Labels) : AnalyticAt ℝ (sectionAt p) q := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ ω (fun z : Labels => z 0) q
    fun_prop
  · change ContDiffAt ℝ ω (fun z : Labels => z 1) q
    fun_prop
  exact contDiffAt_const

lemma exact_section (p : Point) (q : Labels) : base (sectionAt p q) = q := by
  funext i
  fin_cases i <;> rfl

lemma in_disk : z ∈ disk p ρ ↔ 0 < ρ ∧ (z.re-p 0)^2 + (z.im-p 1)^2 < ρ^2 := by
  rw [disk,Metric.mem_ball,dist_eq_norm]
  have he : ‖z-plane p‖^2 = (z.re-p 0)^2 + (z.im-p 1)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      plane_re,plane_im]
    ring
  rw [← he]
  exact ⟨fun hh => ⟨lt_of_le_of_lt (norm_nonneg _) hh,
    (sq_lt_sq₀ (norm_nonneg _) (lt_of_le_of_lt (norm_nonneg _) hh).le).mpr hh⟩,
    fun hh => (sq_lt_sq₀ (norm_nonneg _) hh.1.le).mp hh.2⟩

lemma projection (hx : x ∈ ball p ρ) : plane x ∈ disk p ρ := by
  rw [in_disk,plane_re,plane_im]
  exact ⟨hx.1,lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg (x 2-p 2))) hx.2⟩

lemma section_mem (hq : Hol.coords q ∈ disk p ρ) : sectionAt p q ∈ ball p ρ := by
  rw [in_disk,Hol.coord_re,Hol.coord_im] at hq
  exact ⟨hq.1,by simpa [sectionAt] using hq.2⟩

lemma onto (hz : z ∈ disk p ρ) : ∃ x ∈ ball p ρ, plane x = z := by
  obtain ⟨q,rfl⟩ := Hol.coords.surjective z
  exact ⟨sectionAt p q,section_mem hz,congrArg Hol.coords (exact_section p q)⟩

end Disk
end TranslationODE
end Heat.Flows
