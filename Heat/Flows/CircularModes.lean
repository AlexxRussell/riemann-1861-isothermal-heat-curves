module

public import Heat.Flows.CircularEquations
public import Heat.Flows.PolarHeight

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

namespace Circular
open Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

variable {θ : Scalar} {μ ν η ε : ℝ}
local notation "z₀" => Heat.Weighted.Z

variable {v : germs p}

/-- Fundamental solutions of f'' = μ f with initial data (1,0) and (0,1). -/
def evenMode (μ : ℝ) := fun t : ℝ => if 0 < μ then cosh (√μ*t) else
  if μ < 0 then cos (√(-μ)*t) else 1

def oddMode (μ : ℝ) := fun t : ℝ => if 0 < μ then sinh (√μ*t)/√μ else
  if μ < 0 then sin (√(-μ)*t)/√(-μ) else t

lemma even_analytic (μ t : ℝ) : AnalyticAt ℝ (evenMode μ) t := by
  unfold evenMode
  apply ContDiffAt.analyticAt
  rcases lt_trichotomy 0 μ with h|rfl|h
  · simp only [ite_eq_left h,cosh_eq]
    fun_prop
  · simp
    fun_prop
  simp only [ite_eq_right h.not_gt,ite_eq_left h]
  fun_prop

lemma odd_analytic (μ t : ℝ) : AnalyticAt ℝ (oddMode μ) t := by
  unfold oddMode
  apply ContDiffAt.analyticAt
  rcases lt_trichotomy 0 μ with h|rfl|h
  · simp only [ite_eq_left h,sinh_eq]
    fun_prop
  · simp
    fun_prop
  simp only [ite_eq_right h.not_gt,ite_eq_left h]
  fun_prop

lemma even_deriv (μ t : ℝ) : deriv (evenMode μ) t = μ * oddMode μ t := by
  unfold evenMode oddMode
  rcases lt_trichotomy 0 μ with h|rfl|h
  · simp only [ite_eq_left h]
    rw [((hasDerivAt_id' t).const_mul (√μ)).cosh.deriv,mul_one]
    field_simp
    linear_combination sinh (√μ*t) * Real.sq_sqrt h.le
  · simp
  simp only [ite_eq_right h.not_gt,ite_eq_left h]
  have hn := (Real.sqrt_pos.mpr (neg_pos.mpr h)).ne'
  rw [((hasDerivAt_id' t).const_mul (√(-μ))).cos.deriv,mul_one]
  field_simp
  linear_combination -sin (√(-μ)*t) * Real.sq_sqrt (neg_nonneg.mpr h.le)

lemma odd_deriv (μ t : ℝ) : deriv (oddMode μ) t = evenMode μ t := by
  unfold evenMode oddMode
  rcases lt_trichotomy 0 μ with h|rfl|h
  · simp only [ite_eq_left h]
    rw [deriv_div_const,((hasDerivAt_id' t).const_mul (√μ)).sinh.deriv,mul_one]
    field_simp
  · simp
  simp only [ite_eq_right h.not_gt,ite_eq_left h]
  have hn := (Real.sqrt_pos.mpr (neg_pos.mpr h)).ne'
  rw [deriv_div_const,((hasDerivAt_id' t).const_mul (√(-μ))).sin.deriv,mul_one]
  field_simp

lemma determinant (μ t : ℝ) : evenMode μ t * evenMode μ t -
    μ * oddMode μ t * oddMode μ t = 1 := by
  let A := fun s => evenMode μ s * evenMode μ s - μ * oddMode μ s * oddMode μ s
  have hd (s) (_ : s ∈ (univ : Set ℝ)) : HasDerivAt A 0 s := by
    have hc := (even_analytic μ s).differentiableAt.hasDerivAt
    have hs := (odd_analytic μ s).differentiableAt.hasDerivAt
    refine ((hc.mul hc).sub ((hs.const_mul μ).mul hs)).congr_deriv ?_
    rw [even_deriv,odd_deriv]
    ring
  have he := constant_on_interval isOpen_univ isPreconnected_univ hd t (mem_univ _) 0 (mem_univ _)
  change A t = 1
  rw [he]
  simp [A,evenMode,oddMode]

end Circular
end Transnormal
end Heat.Flows
