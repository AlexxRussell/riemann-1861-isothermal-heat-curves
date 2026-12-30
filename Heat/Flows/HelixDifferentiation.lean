module

public import Heat.Flows.TranslateFourth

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

/-- For the fourth family the first coordinate is the exponentially
scaled angle and the second is the logarithmic radius plus height. -/
def axial (k : ℝ) (s : ℝ) := k*s
def weight (k : ℝ) (s : ℝ) := exp (-k*s)
def scaled (k : ℝ) (θ : Scalar) (x : Point) := θ x * weight k (Heat.Weighted.Z x)
def level (k : ℝ) (x : Point) := log (r x) + axial k (Heat.Weighted.Z x)

lemma axial_diff (k : ℝ) : deriv (axial k) = fun _ => k := by
  funext s
  unfold axial
  simp

lemma weight_diff (k : ℝ) : deriv (weight k) = fun s => -k*weight k s := by
  funext s
  refine (((hasDerivAt_id' s).const_mul (-k)).exp).deriv.trans ?_
  unfold weight
  ring

lemma weight_second (k s : ℝ) : deriv (deriv (weight k)) s = k^2*weight k s := by
  have ha : DifferentiableAt ℝ (weight k) s := by unfold weight; fun_prop
  rw [weight_diff,(ha.hasDerivAt.const_mul (-k)).deriv,weight_diff]
  ring

lemma radial_Z (hr : 0 < r x) : gradient r x ⬝ᵥ gradient Heat.Weighted.Z x = 0 := by
  rw [grad_radius hr,z_grad]
  simp

lemma unit_Z (x : Point) : gradient Heat.Weighted.Z x ⬝ᵥ gradient Heat.Weighted.Z x = 1 := by simp [z_grad]

lemma log_grad (hr : 0 < r x) : gradient (log ∘ r) x = (r x)⁻¹ • gradient r x := by
  rw [grad_scalar (radial_analytic hr).differentiableAt (differentiableAt_log hr.ne'),deriv_log]

lemma log_lap (hr : 0 < r x) : laplacian (log ∘ r) x = 0 := by
  have hn := hr.ne'
  have hh : ContDiffAt ℝ 2 log (r x) := by fun_prop
  rw [lap_scalar (radial_analytic hr).contDiffAt hh,radius_unit hr,lap_radius hr,deriv_log',
    (hasDerivAt_inv hn).deriv]
  field_simp
  ring

lemma axial_grad (k : ℝ) (x : Point) : gradient (axial k ∘ Heat.Weighted.Z) x = k • gradient Heat.Weighted.Z x := by
  rw [grad_scalar (by unfold Heat.Weighted.Z; fun_prop) (by unfold axial; fun_prop),axial_diff]

lemma axial_lap (k : ℝ) (x : Point) : laplacian (axial k ∘ Heat.Weighted.Z) x = 0 := by
  rw [lap_scalar (smooth_Z x) (by unfold axial; fun_prop),axial_diff,lap_Z]
  simp

lemma weight_grad (k : ℝ) (x : Point) :
    gradient (weight k ∘ Heat.Weighted.Z) x = (-k*weight k (Heat.Weighted.Z x)) • gradient Heat.Weighted.Z x := by
  rw [grad_scalar (by unfold Heat.Weighted.Z; fun_prop) (by unfold weight; fun_prop),weight_diff]

lemma weight_lap (k : ℝ) (x : Point) :
    laplacian (weight k ∘ Heat.Weighted.Z) x = k^2 * weight k (Heat.Weighted.Z x) := by
  rw [lap_scalar (smooth_Z x) (by unfold weight; fun_prop),weight_second,lap_Z,unit_Z]
  ring

end Helix
end Translation
end Transnormal
end Heat.Flows
