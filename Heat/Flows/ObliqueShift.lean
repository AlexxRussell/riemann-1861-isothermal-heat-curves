module

public import Heat.Flows.ObliqueOde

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

def Relations.shift (N : Relations) (s : ℝ) := 2 * N.p s / deriv N.p s

lemma Ode.shift_analytic (h : Ode N s) : AnalyticAt ℝ N.shift s :=
  (analyticAt_const.mul h.smooth.1).div h.smooth.1.deriv h.slope

lemma Ode.shift_ne (h : Ode N s) : N.shift s ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero h.leading) h.slope

lemma Ode.shift_deriv (h : Ode N s) : HasDerivAt N.shift 1 s := by
  have hp := h.smooth.1.differentiableAt.hasDerivAt
  have hq := h.smooth.1.deriv.differentiableAt.hasDerivAt
  convert (hp.const_mul 2).div hq h.slope using 1 <;> try rfl
  rw [eq_div_iff (pow_ne_zero 2 h.slope)]
  linear_combination -h.quadratic

lemma Ode.weight (h : Ode N s) : N.shift s * deriv N.p s = 2*N.p s :=
  div_mul_cancel₀ _ h.slope

lemma Ode.weight_axial (h : Ode N s) : N.shift s * deriv N.l s = N.l s := by
  apply mul_left_cancel₀ h.slope
  linear_combination deriv N.l s * h.weight - h.axial

end Oblique
end Circular
end Transnormal
end Heat.Flows
