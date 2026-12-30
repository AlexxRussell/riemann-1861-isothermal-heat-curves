module

public import Heat.Helmholtz.NullLine
public import Heat.Helmholtz.SheetGram

@[expose] public section

/-! Elementary complex directional calculus for the product converse. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol

variable {x : Point} {a b : Scalar} {f g : Point → ℂ} {d : ℝ} {h : ℂ → ℂ}

def E' (f : Point → ℂ) (x : Point) := D (axis 0) f x + I*D (axis 1) f x

lemma E'_congr (he : f =ᶠ[𝓝 x] g) : E' f x = E' g x := by
  rw [E',E',D_congr _ he,D_congr _ he]

lemma D_complex_mul (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (u : Point) :
    D u (fun y => f y*g y) x = D u f x * g x + f x * D u g x :=
  (D_line u (hf.mul hg)).unique (((D_line u hf).fun_mul (D_line u hg)).congr_deriv (by simp))

lemma E'_mul (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (he : E' f x = 0) :
    E' (fun y => f y*g y) x = f x*E' g x := by
  rw [E',E',D_complex_mul hf hg,D_complex_mul hf hg]
  unfold E' at he
  linear_combination g x * he

lemma E'_E (ha : AnalyticAt ℝ a x) : E' (E a) x = E₂ a x := by
  have hr (u : Point) : (D u (E a) x).re = D u (D (axis 0) a) x := by
    simpa [E] using (D_component (E_analytic ha) u reCLM).symm
  have hi (u : Point) : (D u (E a) x).im = D u (D (axis 1) a) x := by
    simpa [E] using (D_component (E_analytic ha) u imCLM).symm
  apply Complex.ext <;> simp [E',E₂,hr,hi]
  ring

lemma E_real_scale (ha : AnalyticAt ℝ a x) (he : b =ᶠ[𝓝 x] fun y => d * a y) :
    E b x = d*E a x := by
  have hd : AnalyticAt ℝ (fun _ : Point => d) x := analyticAt_const
  rw [E,E,D_congr _ he,D_congr _ he,D_mul _ hd ha,D_mul _ hd ha,D_const,D_const]
  push_cast
  ring

lemma E₂_real_scale (ha : AnalyticAt ℝ a x) (he : b =ᶠ[𝓝 x] fun y => d * a y) :
    E₂ b x = d*E₂ a x := by
  have hh : E b =ᶠ[𝓝 x] fun y => (d:ℂ)*E a y := by
    filter_upwards [ha.eventually_analyticAt,eventually_eventually_nhds.mpr he] with y hy he
    exact E_real_scale hy he
  have hb : AnalyticAt ℝ b x := (analyticAt_const.mul ha).congr he.symm
  have hd : AnalyticAt ℝ (fun _ : Point => (d:ℂ)) x := analyticAt_const
  rw [← E'_E hb,← E'_E ha,E'_congr hh,E'_mul hd (E_analytic ha)]
  simp [E']

lemma E_first (ha : AnalyticAt ℂ h (Hol.proj x)) (α : ℝ) :
    E (firstMode α h) x = (Real.exp (α*x 2) : ℂ) * conj (deriv h (Hol.proj x)) := by
  have hh := mode_analytic reCLM α ha
  unfold E firstMode
  rw [D_axis hh,D_axis hh,mode_grad _ _ ha]
  apply Complex.ext <;> simp [mode]
  ring

lemma E_second (ha : AnalyticAt ℂ h (Hol.proj x)) (β : ℝ) :
    E (secondMode β h) x = I*(Real.exp (β*x 2) : ℂ)*conj (deriv h (Hol.proj x)) := by
  have hh := mode_analytic imCLM β ha
  unfold E secondMode
  rw [D_axis hh,D_axis hh,mode_grad _ _ ha]
  apply Complex.ext <;> simp [mode]
  ring

def Noncharacteristic (a b : Scalar) (x : Point) :=
  (tangent a b x 0 : ℂ) + I*(tangent a b x 1:ℂ) ≠ 0

end Heat.Helmholtz.Null
