module

public import Heat.Flows.TranslateFourth
public import Heat.Flows.TransRegime
public import Heat.Flows.HolHarmonic
public import Heat.Flows.SharpMarked
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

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


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

namespace Conformal
open Heat.Weighted
variable {ζ j j' : ℂ → ℂ} {D : ℂ} {c : Point} {ρ : ℝ}

def plane (x : Point) := Hol.coords (pair Heat.Weighted.X Polar.second x)

def realOf (j : ℂ → ℂ) : Scalar := Hol.realPart j ∘ pair Heat.Weighted.X Polar.second

lemma real_eq (j : ℂ → ℂ) (x : Point) : realOf j x = (j (plane x)).re := rfl

lemma plane_re (x : Point) : (plane x).re = x 0 := Hol.coord_re _
lemma plane_im (x : Point) : (plane x).im = x 1 := Hol.coord_im _

lemma plane_pair (x : Point) : AnalyticAt ℝ (pair Heat.Weighted.X Polar.second) x := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ ω (fun y : Point => y 0) x
    fun_prop
  change ContDiffAt ℝ ω (fun y : Point => y 1) x
  fun_prop

lemma analytic_plane (x : Point) : AnalyticAt ℝ plane x :=
  (Hol.coords.analyticAt _).comp (plane_pair x)

lemma real_analytic (h : AnalyticAt ℂ j (plane x)) : AnalyticAt ℝ (realOf j) x :=
  (Hol.real_analytic (z := pair Heat.Weighted.X Polar.second x) h).comp (plane_pair x)

lemma real_grad (h : AnalyticAt ℂ j (plane x)) :
    gradient (realOf j) x = ![(deriv j (plane x)).re,-(deriv j (plane x)).im,0] := by
  let q := pair Heat.Weighted.X Polar.second x
  have hd : DifferentiableAt ℂ j (Hol.coords q) := h.differentiableAt
  have hh := grad_chain (a := Heat.Weighted.X) (b := Polar.second) (p := x)
    (by unfold Heat.Weighted.X;fun_prop) (by unfold Polar.second;fun_prop)
    (Hol.real_analytic (z := q) h).differentiableAt
  change gradient (realOf j) x = step e₁ (Hol.realPart j) q • gradient Heat.Weighted.X x +
    step e₂ (Hol.realPart j) q • gradient Polar.second x at hh
  rw [hh,Hol.real_step hd,Hol.real_step hd,x_grad,Polar.second_grad]
  funext i
  fin_cases i <;> simp [q,plane]

lemma real_lap (h : AnalyticAt ℂ j (plane x)) : laplacian (realOf j) x = 0 := by
  let q := pair Heat.Weighted.X Polar.second x
  have hh := lap_chain (a := Heat.Weighted.X) (b := Polar.second) (p := x)
    (smooth_X x) (by unfold Polar.second;fun_prop) (Hol.real_analytic (z := q) h).contDiffAt
  have hz : drift Heat.Weighted.X Polar.second x = 0 := by
    funext i
    fin_cases i <;> simp [drift,pair,lap_X,Polar.lap_second]
  have he : gram Heat.Weighted.X Polar.second x = ![1,0,1] := by
    simp [gram,x_grad,Polar.second_grad]
  rw [hz,he,map_zero,add_zero,normal_steps (Hol.real_analytic (z := q) h),dot₃] at hh
  simp only [cons_val,mul_zero,mul_one,add_zero] at hh
  exact hh.trans (Hol.real_harmonic (z := q) h)

end Conformal
end Translation
end Transnormal
end Heat.Flows
