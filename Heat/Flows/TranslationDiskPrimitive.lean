module

public import Heat.Flows.TranslationDiskHarmonic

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

namespace Harmonic
variable (hf : Harmonic p ρ f)
include hf

lemma grad (hx : x ∈ ball p ρ) :
    gradient f x = ![(Hol.gradC (f ∘ sectionAt p) (plane x)).re,
      -(Hol.gradC (f ∘ sectionAt p) (plane x)).im,0] := by
  have hh := (descends hf.analytic hf.fixed).eventuallyEq_of_mem ((open_ball p ρ).mem_nhds hx)
  have ha := hf.value (q := base x) (projection hx)
  rw [grad_congr hh,show plane x = Hol.coords (base x) from rfl,Hol.grad_eval]
  unfold base
  rw [grad_chain (a := Heat.Weighted.X) (b := Polar.second) (p := x)
    (by unfold Heat.Weighted.X;fun_prop) (by unfold Polar.second;fun_prop)
    ha.differentiableAt,x_grad,Polar.second_grad]
  funext i
  fin_cases i <;> simp [step]

theorem complex (hr : 0 < ρ) : ∃ j, AnalyticOnNhd ℂ j (disk p ρ) ∧
    EqOn f (realOf j) (ball p ρ) := by
  obtain ⟨j,hc,hj⟩ := hf.holomorphic.isExactOn_ball.with_val_at (plane p) (f p)
  have ha : AnalyticOnNhd ℂ j (disk p ρ) :=
    (show DifferentiableOn ℂ j (disk p ρ) from fun _ hz =>
      (hj _ hz).differentiableAt.differentiableWithinAt).analyticOnNhd Metric.isOpen_ball
  refine ⟨j,ha,?_⟩
  have hd (x) (hx : x ∈ ball p ρ) : DifferentiableAt ℝ (f-realOf j) x :=
    (hf.analytic _ hx).differentiableAt.sub (real_analytic (ha _ (projection hx))).differentiableAt
  have he (x) (hx : x ∈ ball p ρ) : fderiv ℝ (f-realOf j) x = 0 := by
    have hg : gradient f x = gradient (realOf j) x := by
      rw [hf.grad hx,real_grad (ha _ (projection hx)),(hj _ (projection hx)).deriv]
    have ha' := (hf.analytic _ hx).differentiableAt
    have hb' := (real_analytic (ha _ (projection hx))).differentiableAt
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_sub ha' hb']
    change fderiv ℝ f x v - fderiv ℝ (realOf j) x v = 0
    rw [derivative_dot ha',derivative_dot hb',hg,sub_self]
  obtain ⟨c,h⟩ := (open_ball p ρ).exists_is_const_of_fderiv_eq_zero
    (preconnected_ball _ _) (fun _ hx => (hd _ hx).differentiableWithinAt) he
  have hm := h p (mem_ball hr)
  simp only [Pi.sub_apply,real_eq,hc,Complex.ofReal_re,sub_self] at hm
  exact fun x hx => sub_eq_zero.mp ((h x hx).trans hm.symm)

end Harmonic

end Disk
end TranslationODE
end Heat.Flows
