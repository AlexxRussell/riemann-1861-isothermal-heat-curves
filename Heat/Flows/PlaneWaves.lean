module

public import Heat.Flows.VisibleSpectrum
public import Heat.Weighted.Calculus

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

open Heat.Weighted

def plane (w : Point) (c : ℝ) : Scalar := fun z => w ⬝ᵥ z + c

lemma plane_analytic (w : Point) (c : ℝ) (x : Point) : AnalyticAt ℝ (plane w c) x :=
  anaAdd (anaDot analyticAt_const analyticAt_id) analyticAt_const

lemma plane_grad (w : Point) (c : ℝ) : gradient (plane w c) = fun _ => w := by
  funext x
  apply dotProduct_eq
  intro z
  have hw : AnalyticAt ℝ (fun _ : Point => w) x := analyticAt_const
  have hc : AnalyticAt ℝ (fun _ : Point => c) x := analyticAt_const
  have hi : AnalyticAt ℝ (fun x : Point => x) x := analyticAt_id
  rw [← D_grad z (plane_analytic w c x)]
  unfold plane
  rw [D_add z (anaDot hw hi) hc,D_dot z hw hi,D_const,D_const,D_id,zero_dotProduct,zero_add,
    add_zero]

lemma plane_lap (w : Point) (c : ℝ) (x : Point) : laplacian (plane w c) x = 0 := by
  rw [lap_trace (plane_analytic w c x),plane_grad]
  simp

lemma plane_smooth (w : Point) (c : ℝ) : ContDiff ℝ 2 (plane w c) :=
  contDiff_iff_contDiffAt.mpr fun _ => (plane_analytic _ _ _).contDiffAt

lemma cosine_mode (w : Point) (c : ℝ) :
    Eigen (cos ∘ plane w c) (-(w ⬝ᵥ w)) := by
  refine ⟨contDiff_cos.comp (plane_smooth _ _),fun x => ?_⟩
  rw [lap_scalar (plane_smooth _ _).contDiffAt contDiff_cos.contDiffAt,plane_grad,plane_lap,
    Real.deriv_cos',deriv.fun_neg,Real.deriv_sin,Function.comp_apply]
  ring

lemma sine_mode (w : Point) (c : ℝ) :
    Eigen (sin ∘ plane w c) (-(w ⬝ᵥ w)) := by
  refine ⟨contDiff_sin.comp (plane_smooth _ _),fun x => ?_⟩
  rw [lap_scalar (plane_smooth _ _).contDiffAt contDiff_sin.contDiffAt,plane_grad,plane_lap,
    Real.deriv_sin,Real.deriv_cos,Function.comp_apply]
  ring

end Frequencies
end Heat.Flows
