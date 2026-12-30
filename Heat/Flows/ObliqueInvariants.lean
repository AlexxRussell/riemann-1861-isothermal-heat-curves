module

public import Heat.Flows.ObliqueShift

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

def Relations.scale (N : Relations) (s : ℝ) := N.p s / (N.shift s)^2
def Relations.ratio (N : Relations) (s : ℝ) := N.l s / N.shift s
def Relations.energy (N : Relations) (s : ℝ) := N.t s / N.p s + N.l s * N.shift s

lemma Ode.scale_deriv (h : Ode N s) : HasDerivAt N.scale 0 s := by
  have hp := h.smooth.1.differentiableAt.hasDerivAt
  convert hp.div (h.shift_deriv.pow 2) (pow_ne_zero 2 h.shift_ne) using 1 <;> try rfl
  simp only [Pi.pow_apply]
  rw [eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 h.shift_ne))]
  norm_num
  linear_combination -N.shift s * h.weight

lemma Ode.ratio_deriv (h : Ode N s) : HasDerivAt N.ratio 0 s := by
  have hl := h.smooth.2.2.2.2.differentiableAt.hasDerivAt
  convert hl.div h.shift_deriv h.shift_ne using 1 <;> try rfl
  rw [eq_div_iff (pow_ne_zero 2 h.shift_ne)]
  linear_combination -h.weight_axial

lemma Ode.energy_deriv (h : Ode N s) : HasDerivAt N.energy 0 s := by
  have hp := h.smooth.1.differentiableAt.hasDerivAt
  have hl := h.smooth.2.2.2.2.differentiableAt.hasDerivAt
  have ht := h.smooth.2.1.differentiableAt.hasDerivAt
  convert (ht.div hp h.leading).add (hl.mul h.shift_deriv) using 1 <;> try rfl
  rw [← sub_eq_iff_eq_add,eq_div_iff (pow_ne_zero 2 h.leading)]
  linear_combination h.drive - N.p s ^ 2 * h.weight_axial

end Oblique
end Circular
end Transnormal
end Heat.Flows
