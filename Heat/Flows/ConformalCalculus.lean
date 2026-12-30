module

public import Heat.Flows.ConformalPrimitive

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

namespace Branch
variable (h : Branch B d k D ζ) (hx : x ∈ B)
include h hx

lemma symbol_analytic : AnalyticAt ℂ (symbol D k ∘ ζ) (plane x) :=
  (show Differentiable ℂ (symbol D k) from fun z =>
    (symbol_deriv D k z).differentiableAt).analyticAt _ |>.comp (h.analytic _ hx)

lemma symbol_slope : deriv (symbol D k ∘ ζ) (plane x) =
    (k:ℂ)*symbol D k (ζ (plane x)) * deriv ζ (plane x) :=
  ((symbol_deriv D k _).comp (plane x) (h.analytic _ hx).differentiableAt.hasDerivAt).deriv

lemma symbol_regular : deriv (symbol D k ∘ ζ) (plane x) ≠ 0 := by
  rw [h.symbol_slope hx,h.slope _ hx]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h.frequency)
    (symbol_nonzero h.amplitude _ _)) (mul_ne_zero (Complex.ofReal_ne_zero.mpr h.scale.ne')
      (Complex.exp_ne_zero _))

lemma length : ‖deriv ζ (plane x)‖^2 = d^2 * exp (2*label D k ζ x) := by
  rw [h.slope _ hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_exp,
    two_mul,Real.exp_add]
  simp only [sq,label,real_eq,Function.comp_apply]

lemma level_analytic : AnalyticAt ℝ (level ζ) x := by
  have hz : AnalyticAt ℝ Heat.Weighted.Z x := by apply ContDiffAt.analyticAt;unfold Heat.Weighted.Z;fun_prop
  exact hz.add (real_analytic (h.analytic _ hx))

lemma label_analytic : AnalyticAt ℝ (label D k ζ) x := real_analytic (h.symbol_analytic hx)

lemma level_grad : gradient (level ζ) x = gradient Heat.Weighted.Z x + gradient (realOf ζ) x :=
  Heat.Weighted.grad_add (by unfold Heat.Weighted.Z;fun_prop) (real_analytic (h.analytic _ hx)).differentiableAt

lemma level_lap : laplacian (level ζ) x = 0 :=
  (Heat.Weighted.lap_add (smooth_Z x) (real_analytic (h.analytic _ hx)).contDiffAt).trans
    (by rw [lap_Z,real_lap (h.analytic _ hx),add_zero])

lemma label_lap : laplacian (label D k ζ) x = 0 := real_lap (h.symbol_analytic hx)

lemma level_norm :
    gradient (level ζ) x ⬝ᵥ gradient (level ζ) x = 1+d^2*exp (2*label D k ζ x) := by
  have ha := h.analytic _ hx
  rw [h.level_grad hx,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm (gradient Heat.Weighted.Z x) (gradient (realOf ζ) x),real_Z ha,real_norm ha,h.length hx]
  simp [z_grad]

lemma level_label :
    gradient (level ζ) x ⬝ᵥ gradient (label D k ζ) x =
      k * label D k ζ x * d^2 * exp (2 * label D k ζ x) := by
  have hb := h.symbol_analytic hx
  rw [h.level_grad hx,add_dotProduct,label,dotProduct_comm (gradient Heat.Weighted.Z x),real_Z hb,
    zero_add,real_weight (h.analytic _ hx) hb (h.symbol_slope hx),h.length hx]
  simp [label,real_eq,mul_assoc]

lemma label_norm : gradient (label D k ζ) x ⬝ᵥ gradient (label D k ζ) x =
    k^2 * ‖symbol D k (ζ (plane x))‖^2 * (d^2*exp (2*label D k ζ x)) := by
  unfold label
  rw [real_norm (h.symbol_analytic hx),h.symbol_slope hx,norm_mul,norm_mul,mul_pow,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,h.length hx]
  rfl

end Branch

end Conformal
end Translation
end Transnormal
end Heat.Flows
