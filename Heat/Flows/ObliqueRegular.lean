module

public import Heat.Flows.ObliqueDeterminant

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

variable {R S T₀ : Row}

lemma Valid.d₁ (h : Valid R b x) (k : Valid S b x) :
    AnalyticAt ℝ (Oblique.d₁ R S) (b x) := k.left.sub h.left

lemma Valid.d₂ (h : Valid R b x) (k : Valid S b x) :
    AnalyticAt ℝ (Oblique.d₂ R S) (b x) :=
  (analyticAt_const.mul k.left).sub (analyticAt_const.mul h.left)

lemma Valid.d₃ (h : Valid R b x) (k : Valid S b x) :
    AnalyticAt ℝ (Oblique.d₃ R S) (b x) := k.right.sub h.right

lemma Triple.det_analytic (h : Triple R S T₀ b x) :
    AnalyticAt ℝ (det R S T₀) (b x) :=
  (analyticAt_const.mul (h.one.d₁ h.three)).sub (analyticAt_const.mul (h.one.d₁ h.two))

lemma Triple.top_analytic (h : Triple R S T₀ b x) :
    AnalyticAt ℝ (top R S T₀) (b x) :=
  ((h.one.d₂ h.two).mul (h.one.d₁ h.three)).sub ((h.one.d₂ h.three).mul (h.one.d₁ h.two))

lemma Triple.rest_analytic (h : Triple R S T₀ b x) :
    AnalyticAt ℝ (rest R S T₀) (b x) :=
  ((h.one.d₃ h.two).mul (h.one.d₁ h.three)).sub ((h.one.d₃ h.three).mul (h.one.d₁ h.two))

lemma Triple.width (h : Triple R S T₀ b x) (k : Triple R S T₀ b y)
    (hx : 0 < r x) (hr : r y = r x) (he : b y = b x)
    (ha : axial b y = axial b x) (hv : verticalSq b y = verticalSq b x) :
    Surface.width b y = Surface.width b x := by
  have hi := axial_unique h.one.law.self_of_nhds h.two.law.self_of_nhds k.one.law.self_of_nhds
    k.two.law.self_of_nhds h.left he ha hv
  rw [speeds (hr.symm ▸ hx),speeds hx,hi,hv,hr]

lemma Triple.singular (h : Triple R S T₀ b x) (hd : det R S T₀ (b x) = 0) :
    verticalSq b x = -rest R S T₀ (b x) / top R S T₀ (b x) := by
  apply (eq_div_iff (h.nonsingular hd)).mpr
  have hh := h.eliminate
  rw [hd] at hh
  linear_combination -hh

end Oblique
end Circular
end Transnormal
end Heat.Flows
