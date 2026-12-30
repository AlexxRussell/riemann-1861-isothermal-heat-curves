module

public import Heat.Flows.TranslationPlaneForm
public import Heat.Flows.UnitNormalSnapshot

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (Frac germ germ_zero germ_eq)
open Moving.Spatial (space)
variable {B U : Set Point} {r s f g : Scalar} {o x : Point} {I : Set ℝ} {u : ℝ → Scalar}

lemma axis_germ (hr : AnalyticAt ℝ r o) (i : Fin 3) (t : ℝ)
    (hm : ∀ᶠ y in 𝓝 o, gradient r y i = t) :
    Null.dir (axis i) (germ hr) = Null.C o t := by
  rw [Null.dir_germ,Null.germ_const]
  filter_upwards [hr.eventually_analyticAt,hm] with y hy he
  exact (Null.D_axis hy i).trans he

lemma exponential (hs : AnalyticAt ℝ s o) (i : Fin 3) :
    Null.dir (axis i) (germ hs.rexp) = germ hs.rexp * Null.dir (axis i) (germ hs) := by
  rw [Null.dir_germ,Null.dir_germ,Null.germ_mul,germ_eq]
  filter_upwards [hs.eventually_analyticAt] with y hy
  rw [Null.D_axis hy.rexp,Pi.mul_apply,Null.D_axis hy]
  change gradient (Real.exp ∘ s) y i = Real.exp (s y)*gradient s y i
  rw [Weighted.grad_scalar hy.differentiableAt Real.differentiableAt_exp,
    Real.deriv_exp,Pi.smul_apply,smul_eq_mul]

lemma log_germ (hs : AnalyticAt ℝ s o) (hz : ∀ᶠ y in 𝓝 o, gradient s y 2 = 0) :
    Log (germ hs.rexp) (germ hs) := by
  have hh : Null.Z (germ hs) = 0 := (axis_germ hs 2 0 hz).trans (map_zero _)
  refine ⟨Null.germ_ne _ (Real.exp_pos (s o)).ne',exponential hs 0,exponential hs 1,?_,hh⟩
  change Null.dir (axis 2) (germ hs.rexp) = 0
  rw [exponential hs 2]
  exact mul_eq_zero.mpr (Or.inr hh)

lemma lap_germ (hr : AnalyticAt ℝ r o) :
    Null.lap (germ hr) = germ (Fiber.anaLap hr) := by
  rw [← Moving.Spatial.lap,Moving.Spatial.laplacian_germ]

lemma speed_germ (hr : AnalyticAt ℝ r o) (hs : AnalyticAt ℝ s o)
    (he : ∀ᶠ y in 𝓝 o, gradient r y ⬝ᵥ gradient r y = 1 + exp (s y)^2) :
    Null.G (germ hr) (germ hr) = 1 + germ hs.rexp ^ 2 := by
  have hc : AnalyticAt ℝ (fun _ : Point => (1:ℝ)) o := analyticAt_const
  have hh : germ hc = 1 := ((Null.germ_const hc 1).mpr EventuallyEq.rfl).trans (map_one _)
  rw [Null.dot_germ,← hh,pow_two,Null.germ_mul,Null.germ_add,germ_eq]
  simpa only [EventuallyEq,Pi.add_apply,Pi.mul_apply,Function.comp_apply,pow_two] using he

end Spatial

end TranslationODE
end Heat.Flows
