module

public import Heat.Flows.ObliqueFree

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

structure Data where
  β : ℝ → ℝ
  l : ℝ → ℝ
  p : ℝ → ℝ
  t : ℝ → ℝ
  γ : ℝ → ℝ
  n : ℝ → ℝ

variable {R S T₀ : Row} {K : Data}

def Data.analytic (K : Data) (s : ℝ) :=
  AnalyticAt ℝ K.β s ∧ AnalyticAt ℝ K.l s ∧ AnalyticAt ℝ K.p s ∧ AnalyticAt ℝ K.t s ∧
    AnalyticAt ℝ K.γ s ∧ AnalyticAt ℝ K.n s

def Data.correct (K : Data) (b : Scalar) (y : Point) :=
  axial b y = K.β (b y) * verticalSq b y + K.l (b y) ∧
  angularSq b y = K.p (b y) * verticalSq b y + K.t (b y) ∧
  circle b y = K.γ (b y) * verticalSq b y + K.n (b y)

def slope (R S T₀ : Row) (z : ℝ) := top R S T₀ z / det R S T₀ z
def intercept (R S T₀ : Row) (z : ℝ) := rest R S T₀ z / det R S T₀ z

def firstPart (R S T₀ : Row) (z : ℝ) := (v R S * slope R S T₀ z - d₂ R S z) / d₁ R S z
def secondPart (R S T₀ : Row) (z : ℝ) := (v R S * intercept R S T₀ z - d₃ R S z) / d₁ R S z

def data (R S T₀ : Row) : Data where
  β := slope R S T₀
  l := intercept R S T₀
  p := firstPart R S T₀
  t := secondPart R S T₀
  γ z := R.m z * (firstPart R S T₀ z + R.scale) - R.scale * slope R S T₀ z
  n z := R.m z * secondPart R S T₀ z + R.n z - R.scale * intercept R S T₀ z

lemma Triple.analytic (h : Triple R S T₀ b x) (hd : det R S T₀ (b x) ≠ 0) :
    (data R S T₀).analytic (b x) := by
  have hb : AnalyticAt ℝ (slope R S T₀) (b x) := h.top_analytic.div h.det_analytic hd
  have hl : AnalyticAt ℝ (intercept R S T₀) (b x) := h.rest_analytic.div h.det_analytic hd
  have hp : AnalyticAt ℝ (firstPart R S T₀) (b x) :=
    ((analyticAt_const.mul hb).sub (h.one.d₂ h.two)).div (h.one.d₁ h.two) h.left
  have ht : AnalyticAt ℝ (secondPart R S T₀) (b x) :=
    ((analyticAt_const.mul hl).sub (h.one.d₃ h.two)).div (h.one.d₁ h.two) h.left
  exact ⟨hb,hl,hp,ht,(h.one.left.mul (hp.add analyticAt_const)).sub (analyticAt_const.mul hb),
    ((h.one.left.mul ht).add h.one.right).sub (analyticAt_const.mul hl)⟩

lemma Triple.correct (h : Triple R S T₀ b x) (hd : det R S T₀ (b x) ≠ 0) :
    (data R S T₀).correct b x := by
  have ha : axial b x = slope R S T₀ (b x) * verticalSq b x + intercept R S T₀ (b x) := by
    rw [slope,intercept,div_mul_eq_mul_div,← add_div,eq_div_iff hd,mul_comm]
    exact h.eliminate
  have hp : angularSq b x = firstPart R S T₀ (b x) * verticalSq b x + secondPart R S T₀ (b x) := by
    rw [firstPart,secondPart,div_mul_eq_mul_div,← add_div,eq_div_iff h.left]
    have hz := subtract h.one.law.self_of_nhds h.two.law.self_of_nhds
    rw [ha] at hz
    linear_combination -hz
  refine ⟨ha,hp,?_⟩
  have hv := h.one.law.self_of_nhds
  unfold Holds at hv
  rw [ha,hp] at hv
  simp only [data]
  linear_combination hv

end Oblique
end Circular
end Transnormal
end Heat.Flows
