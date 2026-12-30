module

public import Heat.Flows.ShearSpatialGlobal
public import Heat.Helmholtz.EnvelopeScalar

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

open Transnormal
namespace Projects
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}

lemma differentiated (u v : Point) (hf : AnalyticAt ℝ f o) :
    D v (gradient f) o ⬝ᵥ u = gradient (D v f) o ⬝ᵥ u := by
  have he : D v f =ᶠ[𝓝 o] fun y => gradient f y ⬝ᵥ v :=
    hf.eventually_analyticAt.mono fun _ hy => D_grad v hy
  rw [← D_grad u (anaD hf v),D_congr _ he,
    D_dot u (anaGrad hf) (B := fun _ => v) analyticAt_const,D_const,dotProduct_zero,
    add_zero,D_grad_symm v u hf]

lemma differentiated_orthogonal (hr : AnalyticAt ℝ r o) (hs : AnalyticAt ℝ s o)
    (ho : ∀ᶠ y in 𝓝 o, gradient r y ⬝ᵥ gradient s y = 0) (v : Point) :
    gradient (D v r) o ⬝ᵥ gradient s o + gradient (D v s) o ⬝ᵥ gradient r o = 0 := by
  have he : (fun y => gradient r y ⬝ᵥ gradient s y) =ᶠ[𝓝 o] fun _ => 0 := ho
  have ha := D_dot v (anaGrad hr) (anaGrad hs)
  rw [D_congr _ he,D_const,differentiated _ _ hr,dotProduct_comm (gradient r o),
    differentiated _ _ hs] at ha
  exact ha.symm

end Projects
end Spatial
end Moving
end Heat.Flows
