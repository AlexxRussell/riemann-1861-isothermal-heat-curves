module

public import Heat.Flows.ObliqueAxis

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

def flatPoint (p : Labels) : Point := ![p 0,p 1,0]
def planar (o : Point) (p : Labels) := Polar.angle o (flatPoint p)
def angle (R : Placement) (o : Point) : Scalar := planar (R.project o) ∘ pair R.z R.lat

lemma angle_apply (R : Placement) (o x : Point) :
    R.angle o x = Polar.angle (R.project o) (R.project x) := rfl

lemma flat_analytic (p : Labels) : AnalyticAt ℝ flatPoint p := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [flatPoint] <;> fun_prop

lemma planar_eq (o : Point) : planar o ∘ pair Heat.Weighted.X Polar.second = Polar.angle o := rfl

lemma planar_analytic (hr : 0 < ρ) (hc : ρ ≤ r (R.project o)) (hx : x ∈ ball o ρ) :
    AnalyticAt ℝ (planar (R.project o)) (pair R.z R.lat x) := by
  have ha : AnalyticAt ℝ (Polar.angle (R.project o)) (flatPoint (pair R.z R.lat x)) :=
    (R.project_branch hr hc).ana _ (R.project_ball hx)
  exact ha.comp (flat_analytic _)

lemma angle_analytic (hr : 0 < ρ) (hc : ρ ≤ r (R.project o)) (hx : x ∈ ball o ρ) :
    AnalyticAt ℝ (R.angle o) x := by
  have hu : AnalyticAt ℝ (pair R.z R.lat) x := by
    apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact (R.z_analytic x).contDiffAt
    exact (R.lat_analytic x).contDiffAt
  exact (planar_analytic hr hc hx).comp hu

lemma projected_gram (R : Placement) (x : Point) :
    gram R.z R.lat x = gram Heat.Weighted.X Polar.second (R.project x) := by
  rw [gram,gram,z_grad,lat_grad,x_grad,Polar.second_grad,dotProduct_comm up R.dir,
    perpendicular,dir_unit]
  simp [up]

lemma projected_drift (R : Placement) (x : Point) :
    drift R.z R.lat x = drift Heat.Weighted.X Polar.second (R.project x) := by
  rw [drift,drift,pair,pair,z_lap,lat_lap,lap_X,Polar.lap_second]

end Placement

end Oblique
end Circular
end Transnormal
end Heat.Flows
