module

public import Heat.Flows.PlaneIndex

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

namespace Planar


namespace Plane
open Heat.Weighted
variable (R : Plane) (z : ℂ)
def distanceSq : Scalar :=
  fun y => plane R.r (-z.re) y * plane R.r (-z.re) y +
    plane R.s (-z.im) y * plane R.s (-z.im) y

lemma normSq (x : Point) : R.distanceSq z x = ‖R.proj x - z‖^2 := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [distanceSq,proj,plane,sub_eq_add_neg]

lemma ana (x : Point) : AnalyticAt ℝ (R.distanceSq z) x :=
  anaAdd (anaMul (plane_analytic _ _ x) (plane_analytic _ _ x))
    (anaMul (plane_analytic _ _ x) (plane_analytic _ _ x))

lemma square (x : Point) :
    gradient (R.distanceSq z) x ⬝ᵥ gradient (R.distanceSq z) x = 4*R.distanceSq z x := by
  have ha := (plane_analytic R.r (-z.re) x).differentiableAt
  have hb := (plane_analytic R.s (-z.im) x).differentiableAt
  unfold distanceSq
  rw [grad_add (ha.fun_mul ha) (hb.fun_mul hb),grad_mul ha ha,grad_mul hb hb,
    plane_grad,plane_grad]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    R.unit₁,R.unit₂,R.perp,R.perp']
  ring

lemma lap (x : Point) : laplacian (R.distanceSq z) x = 4 := by
  have ha := (plane_smooth R.r (-z.re)).contDiffAt (x := x)
  have hb := (plane_smooth R.s (-z.im)).contDiffAt (x := x)
  unfold distanceSq
  have h₁ := plane_analytic R.r (-z.re) x
  have h₂ := plane_analytic R.s (-z.im) x
  rw [Heat.Weighted.lap_add (anaMul h₁ h₁).contDiffAt (anaMul h₂ h₂).contDiffAt,Heat.Weighted.lap_mul ha ha,Heat.Weighted.lap_mul hb hb,
    plane_grad,plane_grad,plane_lap,plane_lap,R.unit₁,R.unit₂]
  ring

lemma noncritical {U : Set Point} (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ p ∈ U, gradient (R.distanceSq z) p ≠ 0 := by
  by_contra! hf
  obtain ⟨x,hx⟩ := hn
  have he : R.distanceSq z =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hu.mem_nhds hx] with y hy
    have hs := R.square z y
    rw [hf y hy,zero_dotProduct] at hs
    linarith
  have hh := lap_congr he
  rw [R.lap] at hh
  simp [laplacian,coordinate] at hh

end Plane

end Planar
end Frequencies
end Heat.Flows
