module

public import Heat.Flows.ObliqueDirection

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

variable {R : Placement} {o : Point}
open Heat.Helmholtz.Fiber.Envelope

namespace Placement

def lat (R : Placement) := horizontal R.a R.d
def rise (R : Placement) (x : Point) := r x * R.z x
def dir (R : Placement) : Point := ![R.a,R.d,0]
def up : Point := ![0,0,1]

lemma lat_analytic (R : Placement) (x : Point) : AnalyticAt ℝ R.lat x := by
  unfold lat horizontal
  exact ContDiffAt.analyticAt (by fun_prop)

lemma z_analytic (R : Placement) (x : Point) : AnalyticAt ℝ R.z x := by
  unfold Placement.z altitude
  exact ContDiffAt.analyticAt (by fun_prop)

lemma rise_analytic (R : Placement) (hx : 0 < r x) : AnalyticAt ℝ R.rise x :=
  (Polar.radial_analytic hx).mul (R.z_analytic x)

lemma lat_eq (R : Placement) : R.lat = Surface.height R.dir := by
  funext y
  rw [Surface.height,dot₃]
  simp [lat,horizontal,dir]

lemma lat_grad (R : Placement) (x : Point) : gradient R.lat x = R.dir := by
  rw [R.lat_eq,height_gradient]

lemma lat_lap (R : Placement) (x : Point) : laplacian R.lat x = 0 := by
  rw [R.lat_eq,height_lap]

lemma z_eq (R : Placement) : R.z = fun y => 1 * Surface.height up y +
    0 * Surface.height up y + R.t := by
  funext y
  simp only [Surface.height,dot₃]
  simp [Placement.z,altitude,up]

lemma z_grad (R : Placement) (x : Point) : gradient R.z x = up := by
  have ha : DifferentiableAt ℝ (Surface.height up) x := by
    unfold Surface.height
    simp only [dot₃]
    fun_prop
  rw [R.z_eq,grad_affine ha ha,height_gradient,one_smul,zero_smul,add_zero]

lemma z_lap (R : Placement) (x : Point) : laplacian R.z x = 0 := by
  have ha : ContDiffAt ℝ 2 (Surface.height up) x := by
    unfold Surface.height
    simp only [dot₃]
    fun_prop
  rw [R.z_eq,lap_affine ha ha,height_lap]
  ring

lemma rise_grad (R : Placement) (hx : 0 < r x) (hz : R.z x = 0) :
    gradient R.rise x = r x • up := by
  unfold rise
  rw [grad_mul (Polar.radial_analytic hx).differentiableAt (R.z_analytic x).differentiableAt,
    R.z_grad,hz,zero_smul,zero_add]

lemma dir_unit (R : Placement) : R.dir ⬝ᵥ R.dir = 1 := by
  simpa [dot₃,dir,pow_two] using R.unit

lemma perpendicular (R : Placement) : R.dir ⬝ᵥ up = 0 := by simp [dir,up]

end Placement

end Oblique
end Circular
end Transnormal
end Heat.Flows
