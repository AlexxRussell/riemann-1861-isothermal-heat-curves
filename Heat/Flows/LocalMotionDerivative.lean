module

public import Heat.Flows.Second
public import Heat.Flows.SnapshotSystem

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Quadratic.Motion
open Heat.Helmholtz
open scoped ContDiff

variable (R : Motion) {B U : Set Point} {f g : Scalar} {x : Point}
    {I : Set ℝ} {u : ℝ → Scalar}

lemma analytic (x : Point) : AnalyticAt ℝ R.act x := ((R.smooth (n := ω)).contDiffAt).analyticAt

lemma grad_at (hf : DifferentiableAt ℝ f (R.act x)) :
    gradient (f ∘ R.act) x = R.Oᵀ *ᵥ gradient f (R.act x) := by
  funext i
  apply coordinate_of_deriv
  have ha := R.act_along (hasDerivAt_update x i (x i))
  have hd := hf
  rw [← Function.update_eq_self i x] at hd
  apply (hd.hasFDerivAt.comp_hasDerivAt (x i) ha).congr_deriv
  rw [Function.update_eq_self,derivative_dot hf,← dotProduct_transpose_mulVec,
    single_one_dotProduct]

lemma hess_along {γ : ℝ → Point} {v : Point} {t : ℝ}
    (hf : AnalyticAt ℝ f (γ t)) (h : HasDerivAt γ v t) :
    HasDerivAt (gradient f ∘ γ) (spatialHess f (γ t) *ᵥ v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hd : DifferentiableAt ℝ (coordinate i f) (γ t) :=
    (anaCoord (anaGrad hf) i).differentiableAt
  apply (hd.hasFDerivAt.comp_hasDerivAt t h).congr_deriv
  exact derivative_dot hd v

lemma second_at (hf : AnalyticAt ℝ f (R.act x)) :
    spatialHess (f ∘ R.act) x = R.Oᵀ * spatialHess f (R.act x) * R.O := by
  ext i j
  let γ := Function.update x j
  have h := hasDerivAt_update x j (x j)
  have hx : γ (x j) = x := Function.update_eq_self j x
  have h₁ := hess_along (f := f ∘ R.act) (by
    rw [Function.update_eq_self]; exact hf.comp (R.analytic _)) h
  have h₂ := Vec.mul R.Oᵀ (hess_along (f := f) (by
    rw [Function.comp_apply,Function.update_eq_self]; exact hf) (R.act_along h))
  have he : gradient (f ∘ R.act) ∘ γ =ᶠ[𝓝 (x j)] fun s => R.Oᵀ *ᵥ gradient f (R.act (γ s)) := by
    have hc : ContinuousAt (R.act ∘ γ) (x j) := R.cont.continuousAt.comp h.continuousAt
    have hd : AnalyticAt ℝ f ((R.act ∘ γ) (x j)) := by rwa [Function.comp_apply,hx]
    exact (hc.eventually hd.eventually_analyticAt).mono fun _ hy => R.grad_at hy.differentiableAt
  have hh := congrFun (h₁.unique (h₂.congr_of_eventuallyEq he)) i
  simp only [Function.comp_apply,Function.update_eq_self,mulVec_mulVec] at hh
  simpa [Matrix.mul_assoc] using hh

lemma lap_at (hf : AnalyticAt ℝ f (R.act x)) :
    laplacian (f ∘ R.act) x = laplacian f (R.act x) := by
  rw [lap_second,lap_second,R.second_at hf,trace_mul_cycle,R.orth,one_mul]

end Quadratic.Motion
end Heat.Flows
