module

public import Heat.Flows.MovingLift

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s p d q c f : Scalar}

lemma affine (hf : AnalyticAt ℝ f o) (hs : AnalyticAt ℝ s o)
    (hp : AnalyticAt ℝ p o) (hd : AnalyticAt ℝ d o)
    (he : ∀ᶠ x in 𝓝 o, laplacian f x = p x + d x * speed s x) :
    (space o).lap (germ hf) = germ hp + germ hd*(space o).speed (germ hs) := by
  rw [laplacian_germ,speed_germ,germ_mul,germ_add,germ_eq]
  exact he

lemma horizontal (hr : AnalyticAt ℝ r o) (hs : AnalyticAt ℝ s o)
    (hf : Fiber.Basic (tangent r s) o f) :
    (space o).fibre (germ hr) (germ hs) (germ hf.ana) = 0 :=
  basic hr hs hf.ana hf.flat

/-- The real analytic rank-one drift theorem. The speed may be
stationary at the base point. Only its germ along the fibres must vary. -/
theorem no_radial_drift (hr : AnalyticAt ℝ r o) (hs : AnalyticAt ℝ s o)
    (nr : gradient r o ≠ 0) (ns : gradient s o ≠ 0)
    (ho : ∀ᶠ x in 𝓝 o, gradient r x ⬝ᵥ gradient s x = 0)
    (lr : ∀ᶠ x in 𝓝 o, laplacian r x = p x + d x * speed s x)
    (ls : ∀ᶠ x in 𝓝 o, laplacian s x = q x + c x * speed s x)
    (tr : Fiber.Basic (tangent r s) o (speed r))
    (ts : ¬ Fiber.Basic (tangent r s) o (speed s))
    (hp : Fiber.Basic (tangent r s) o p) (hd : Fiber.Basic (tangent r s) o d)
    (hq : Fiber.Basic (tangent r s) o q) (hc : Fiber.Basic (tangent r s) o c) :
    ∀ᶠ x in 𝓝 o, d x = 0 := by
  obtain ⟨H,hH⟩ := scale hr nr
  apply (germ_zero hd.ana).mp
  refine (space o).no_radial_drift ?_ hH ?_ (affine hr hs hp.ana hd.ana lr)
    (affine hs hs hq.ana hc.ana ls) ?_ ?_ (horizontal hr hs hp)
    (horizontal hr hs hd) (horizontal hr hs hq) (horizontal hr hs hc)
  · rw [dot,Null.dot_germ,germ_zero]
    exact ho
  · rw [speed_germ]
    exact germ_ne _ (dot_ne ns)
  · rw [speed_germ]
    exact horizontal hr hs tr
  · rw [speed_germ,fibre,Null.tangent_germ,Ne,germ_zero]
    exact fun h => ts ⟨speed_analytic hs,h⟩

end Spatial

end Moving
end Heat.Flows
