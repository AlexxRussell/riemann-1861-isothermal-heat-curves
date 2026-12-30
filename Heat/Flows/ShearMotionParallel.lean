module

public import Heat.Flows.ShearMotionGradient

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable (R : Motion) (h : LineChart B r s A vertical W V)

lemma transnormal (hf : AnalyticAt ℝ f (R.act x))
    (hp : Depends (f ∘ R.act) (speed (f ∘ R.act)) x) :
    Depends f (speed f) (R.act x) := by
  have hh : Tendsto R.rev.act (𝓝 (R.act x)) (𝓝 x) := by
    simpa only [R.rev_act] using R.rev.cont.continuousAt (x := R.act x) |>.tendsto
  refine ⟨speed_analytic hf,?_⟩
  filter_upwards [hh.eventually hp.perp,hf.eventually_analyticAt] with y hy ha u hu
  have hb : AnalyticAt ℝ f (R.act (R.rev.act y)) := by rwa [R.act_rev]
  have he : speed (f ∘ R.act) =ᶠ[𝓝 (R.rev.act y)] speed f ∘ R.act :=
    (R.cont.continuousAt.eventually hb.eventually_analyticAt).mono fun _ hz => radial R hz
  have hm : gradient (f ∘ R.act) (R.rev.act y) ⬝ᵥ R.Oᵀ *ᵥ u = 0 := by
    rw [R.grad_at hb.differentiableAt,R.scalar,R.act_rev,hu]
  have hd := hy _ hm
  rw [D_congr _ he,D_grad _ ((speed_analytic hb).comp (R.analytic _)),
    R.grad_at (speed_analytic hb).differentiableAt,R.scalar,R.act_rev] at hd
  rwa [D_grad _ (speed_analytic ha)]

end Directed

end Spatial
end Moving
end Heat.Flows
