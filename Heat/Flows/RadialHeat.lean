module

public import Heat.Flows.RadialChain

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace RadialModes
variable {κ μ ν η α β δ A₀ B₀ : ℝ} {l m n : ℝ → ℝ}

variable {g : ℝ → ℝ}

lemma linear (g : ℝ → ℝ) (hl : AnalyticAt ℝ l s) (hm : AnalyticAt ℝ m s) (d : ℝ) :
    radial g (fun x => l x + d*m x) s = radial g l s + d * radial g m s := by
  have h₁ : deriv (fun x => l x + d*m x) =ᶠ[𝓝 s] fun y => deriv l y + d*deriv m y := by
    filter_upwards [hl.eventually_analyticAt,hm.eventually_analyticAt] with y hy hz
    exact (hy.differentiableAt.hasDerivAt.add (hz.differentiableAt.hasDerivAt.const_mul _)).deriv
  have h₂ := ((hl.deriv.differentiableAt.hasDerivAt.add
    (hm.deriv.differentiableAt.hasDerivAt.const_mul d)).congr_of_eventuallyEq h₁).deriv
  unfold radial
  rw [h₂,h₁.self_of_nhds]
  ring

lemma scale (g : ℝ → ℝ) (hl : AnalyticAt ℝ l s) (d : ℝ) :
    radial g (fun x => d*l x) s = d * radial g l s := by
  simpa [radial] using linear g (l := fun _ => 0) analyticAt_const hl d

def mode (ν : ℝ) (l m : ℝ → ℝ) (t s : ℝ) := exp (ν*t) * (l s + t*m s)

lemma valid (hl : AnalyticOnNhd ℝ l J) (hm : AnalyticOnNhd ℝ m J) (ν : ℝ) :
    Good J I (mode ν l m) :=
  (Good.temporal (g := fun t => exp (ν*t)) (fun _ _ => by fun_prop)).mul
    ((Good.static hl).add ((Good.temporal (g := fun t => t) (fun _ _ => by fun_prop)).mul
      (Good.static hm)))

lemma mode_space (hl : AnalyticAt ℝ l s) (hm : AnalyticAt ℝ m s) (ν t : ℝ) :
    deriv (mode ν l m t) s = exp (ν*t) * (deriv l s + t*deriv m s) :=
  ((hl.differentiableAt.hasDerivAt.add (hm.differentiableAt.hasDerivAt.const_mul t)).const_mul
    (exp (ν*t))).deriv

lemma mode_time (ν t s : ℝ) (l m : ℝ → ℝ) :
    time (mode ν l m) t s = ν * mode ν l m t s + exp (ν*t) * m s := by
  refine ((((hasDerivAt_id' t).const_mul ν).exp).mul
    (((hasDerivAt_id' t).mul_const (m s)).const_add (l s))).deriv.trans ?_
  simp only [mode]
  ring

theorem Chain.heat (h : Chain J κ μ l m) (hs : s ∈ J) (ν t : ℝ) :
    time (mode ν l m) t s = radial (fun r => κ/r) (mode ν l m t) s +
      (μ/s^2+ν)*mode ν l m t s := by
  have hl := h.left s hs
  have hm := h.right s hs
  have hv : AnalyticAt ℝ (fun x => l x + t*m x) s :=
    hl.add (analyticAt_const.mul hm)
  rw [mode_time]
  unfold mode
  rw [scale _ hv,linear _ hl hm]
  have h₁ := h.step s hs
  have h₂ := h.endPoint s hs
  unfold op at h₁ h₂
  linear_combination -exp (ν*t)*h₁ - t*exp (ν*t)*h₂

end RadialModes
end Transnormal
end Heat.Flows
