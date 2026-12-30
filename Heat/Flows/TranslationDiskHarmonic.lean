module

public import Heat.Flows.TranslationDiskSlice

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

variable {p x : Point} {q : Labels} {ρ : ℝ} {z : ℂ} {f g : Scalar} {j : ℂ → ℂ}

structure Harmonic (p : Point) (ρ : ℝ) (f : Scalar) : Prop where
  analytic : AnalyticOnNhd ℝ f (ball p ρ)
  fixed : ∀ y ∈ ball p ρ, gradient f y 2 = 0
  lap : ∀ y ∈ ball p ρ, laplacian f y = 0

namespace Harmonic
variable (h : Harmonic p ρ f)
include h

lemma value (hq : Hol.coords q ∈ disk p ρ) : AnalyticAt ℝ (f ∘ sectionAt p) q :=
  (h.analytic _ (section_mem hq)).comp (section_analytic _ _)

lemma reduction (hx : x ∈ ball p ρ) : Hol.harmonicAt (f ∘ sectionAt p) (base x) := by
  have ha := h.value (q := base x) (projection hx)
  have hh := lap_chain (a := Heat.Weighted.X) (b := Polar.second) (p := x)
    (smooth_X x) (by unfold Polar.second;fun_prop) ha.contDiffAt
  have hz : drift Heat.Weighted.X Polar.second x = 0 := by
    funext i
    fin_cases i <;> simp [drift,pair,lap_X,Polar.lap_second]
  have he : gram Heat.Weighted.X Polar.second x = ![1,0,1] := by
    simp [gram,x_grad,Polar.second_grad]
  unfold base at ha
  rw [hz,he,map_zero,add_zero,normal_steps ha,dot₃] at hh
  simp only [cons_val,mul_zero,mul_one,add_zero] at hh
  have hl := h.lap x hx
  rw [lap_congr ((descends h.analytic h.fixed).eventuallyEq_of_mem
    ((open_ball p ρ).mem_nhds hx))] at hl
  exact hh.symm.trans hl

lemma holomorphic : DifferentiableOn ℂ (Hol.gradC (f ∘ sectionAt p)) (disk p ρ) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := onto hz
  exact (Hol.grad_deriv (h.value (q := base x) hz) (h.reduction hx)).differentiableAt.differentiableWithinAt

end Harmonic

end Disk
end TranslationODE
end Heat.Flows
