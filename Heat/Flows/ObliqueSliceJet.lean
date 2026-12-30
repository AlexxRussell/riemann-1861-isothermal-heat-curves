module

public import Heat.Flows.ObliqueLine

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
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {N : Relations}

local notation "z₀" => Heat.Weighted.Z
variable {G₀ : Labels → ℝ} {v q : Labels}

def carried (α : ℝ) (F : Labels → ℝ) (p : Labels) := denom α p * step e₂ F p

lemma carried_analytic (α : ℝ) (hf : AnalyticAt ℝ F p) :
    AnalyticAt ℝ (carried α F) p := (denom_analytic α p).mul (step_analytic hf e₂)

lemma carried_height (α : ℝ) (hf : AnalyticAt ℝ F p) :
    step e₂ (carried α F) p =
    denom α p * step e₂ (step e₂ F) p + 2 * α * p 1 * step e₂ F p := by
  unfold carried
  rw [step_mul e₂ (denom_analytic α p) (step_analytic hf e₂),denom_step]
  simp only [e₂,cons_val]
  ring

lemma carried_flat (hf : AnalyticAt ℝ F p) (hn : denom α p ≠ 0)
    (hh : LineChart.transverse vertical (channel α) F p = 0) :
    step e₂ (carried α F) p = 0 := by
  rw [carried_height α hf]
  rw [LineChart.transverse,normal_steps hf,channel,linear_eval] at hh
  simp only [vertical,Split.last,dot₃,cons_val,mul_zero,mul_one,zero_mul,zero_add,step,speed] at hh
  field_simp [hn] at hh
  simp only [step]
  linear_combination hh

def residual (F G₀ : Labels → ℝ) (p : Labels) :=
  p 0 ^ 2 * (G₀ p - step e₁ (step e₁ F) p) - p 0 * step e₁ F p

def gain (k l : ℝ) (p : Labels) := k - l * p 0 ^ 2

def source (α k l : ℝ) (p : Labels) := p 1 * gain k l p * (α*p 1 ^ 2 - p 0 ^ 2)

lemma carried_reduce (hf : AnalyticAt ℝ F p) (hn : denom α p ≠ 0) (hp : p 0 ≠ 0)
    (hg : G₀ p = LineChart.reduce Transnormal.axis (base (forcing α k l)) F p) :
    denom α p * residual F G₀ p = source α k l p * step e₂ F p := by
  rw [LineChart.reduce,normal_steps hf,base,linear_eval] at hg
  simp only [Transnormal.axis,dot₃,cons_val,mul_zero,mul_one,add_zero,forcing,step] at hg
  simp only [residual,source,gain,step]
  rw [hg]
  field_simp [hn]
  ring

end Oblique
end Circular
end Transnormal
end Heat.Flows
