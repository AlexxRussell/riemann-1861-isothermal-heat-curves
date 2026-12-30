module

public import Heat.Flows.HelixDifferentiation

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

namespace Helix
open Heat.Weighted Polar
variable {θ : Scalar} {c : Point} {ρ : ℝ}

lemma level_analytic (hr : 0 < r x) (k : ℝ) : AnalyticAt ℝ (level k) x := by
  have h : AnalyticAt ℝ log (r x) := by
    have hn := hr.ne'
    apply ContDiffAt.analyticAt
    fun_prop
  exact (h.comp (radial_analytic hr)).add
    (show AnalyticAt ℝ (axial k ∘ Heat.Weighted.Z) x by
      apply ContDiffAt.analyticAt
      unfold axial Heat.Weighted.Z
      fun_prop)

lemma level_grad (hr : 0 < r x) (k : ℝ) :
    gradient (level k) x = (r x)⁻¹ • gradient r x + k • gradient Heat.Weighted.Z x := by
  have hn := hr.ne'
  have hf : DifferentiableAt ℝ (log ∘ r) x :=
    (differentiableAt_log hn).comp x (radial_analytic hr).differentiableAt
  have hg : DifferentiableAt ℝ (axial k ∘ Heat.Weighted.Z) x := by unfold axial Heat.Weighted.Z; fun_prop
  exact (Heat.Weighted.grad_add hf hg).trans (by rw [log_grad hr,axial_grad])

lemma level_lap (hr : 0 < r x) (k : ℝ) : laplacian (level k) x = 0 := by
  have hn := hr.ne'
  have hf : ContDiffAt ℝ 2 (log ∘ r) x :=
    (show ContDiffAt ℝ 2 log (r x) by fun_prop).comp x (radial_analytic hr).contDiffAt
  have hg : ContDiffAt ℝ 2 (axial k ∘ Heat.Weighted.Z) x := by unfold axial Heat.Weighted.Z; fun_prop
  exact (Heat.Weighted.lap_add hf hg).trans (by rw [log_lap hr,axial_lap,add_zero])

lemma level_radial (hr : 0 < r x) (k : ℝ) :
    gradient r x ⬝ᵥ gradient (level k) x = (r x)⁻¹ := by
  rw [level_grad hr,dotProduct_add,dotProduct_smul,dotProduct_smul,radial_Z hr,
    radius_unit hr,smul_eq_mul,smul_zero,mul_one,add_zero]

lemma level_norm (hr : 0 < r x) (k : ℝ) :
    gradient (level k) x ⬝ᵥ gradient (level k) x = 1/(r x)^2 + k^2 := by
  rw [level_grad hr,add_dotProduct,dotProduct_add,dotProduct_add]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,radius_unit hr,unit_Z,
    dotProduct_comm (gradient Heat.Weighted.Z x) (gradient r x),radial_Z hr]
  ring

lemma level_exp (hr : 0 < r x) (k : ℝ) :
    exp (-2*level k x) = weight k (Heat.Weighted.Z x)^2 / r x ^ 2 := by
  have hh : -2*level k x = -k*Heat.Weighted.Z x + -k*Heat.Weighted.Z x - (log (r x) + log (r x)) := by
    unfold level axial
    ring
  rw [hh,exp_sub,exp_add,exp_add,exp_log hr]
  simp only [weight,sq]

end Helix
end Translation
end Transnormal
end Heat.Flows
