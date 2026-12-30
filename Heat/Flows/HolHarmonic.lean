module

public import Heat.Flows.HolCR
public import Heat.Flows.HolExact
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {t : ℝ} {x y : Point} {D : Form} {z : Labels} {U : Set Labels} {F : Profile}

variable {f g : Labels → ℝ} {w : ℂ} {j : ℂ → ℂ} {G : ℝ → ℂ → ℂ}


def harmonicAt (f : Labels → ℝ) (z : Labels) : Prop :=
  step e₁ (step e₁ f) z + step e₂ (step e₂ f) z = 0

def gradC (f : Labels → ℝ) := join (step e₁ f) (-step e₂ f)

lemma grad_eval (f : Labels → ℝ) (z : Labels) :
    gradC f (coords z) = (step e₁ f z : ℂ) - Complex.I * step e₂ f z := by
  simp [gradC,join];ring

lemma step_neg (v : Labels) : step v (-f) z = -step v f z := by
  simp [step,fderiv_neg]

lemma swapped (ha : AnalyticAt ℝ f z) :
    step e₂ (step e₁ f) z = step e₁ (step e₂ f) z := by
  rw [step_second _ _ ha,step_second _ _ ha]
  exact (ha.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq _ _

lemma grad_deriv (ha : AnalyticAt ℝ f z) (hh : harmonicAt f z) :
    HasDerivAt (gradC f)
      ((step e₁ (step e₁ f) z : ℂ) - Complex.I * step e₁ (step e₂ f) z) (coords z) := by
  rw [← swapped ha]
  apply holomorphic (step_analytic ha _).differentiableAt (step_analytic ha _).differentiableAt.neg
  rw [CR,step_neg,step_neg,swapped ha]
  unfold harmonicAt at hh
  exact ⟨rfl,by linarith⟩

lemma grad_analytic (ho : IsOpen U) (ha : AnalyticOnNhd ℝ f U)
    (hh : ∀ z ∈ U, harmonicAt f z) (hz : z ∈ U) :
    AnalyticAt ℂ (gradC f) (coords z) := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(coords.isOpenMap U ho).mem_nhds (mem_image_of_mem _ hz)] with w hw
  obtain ⟨y,hy,rfl⟩ := hw
  exact (grad_deriv (ha _ hy) (hh _ hy)).differentiableAt

lemma grad_hol (hj : DifferentiableAt ℂ j (coords z)) :
    gradC (realPart j) (coords z) = deriv j (coords z) := by
  rw [grad_eval,real_step hj,real_step hj]
  apply Complex.ext <;> simp

lemma grad_germ (hj : AnalyticAt ℂ j (coords z)) :
    gradC (realPart j) =ᶠ[𝓝 (coords z)] deriv j := by
  filter_upwards [hj.eventually_analyticAt] with w hw
  obtain ⟨y,rfl⟩ := coords.surjective w
  exact grad_hol hw.differentiableAt

lemma real_harmonic (hj : AnalyticAt ℂ j (coords z)) : harmonicAt (realPart j) z := by
  have hd := (hj.deriv.differentiableAt.hasDerivAt.congr_of_eventuallyEq (grad_germ hj)).differentiableAt
  have he := (cr hd).2
  rw [gradC,real_join,imag_join,step_neg] at he
  exact add_eq_zero_iff_eq_neg.mpr he.symm

end Hol
end Heat.Flows
