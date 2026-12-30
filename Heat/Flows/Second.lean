module

public import Heat.Flows.Move
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic

/-! The derivative of the gradient is written as a matrix in the
same orthonormal coordinates as the Laplacian. -/

def spatialHess (f : Scalar) (x : Point) : Mat := .of fun i j => coordinate j (coordinate i f) x

lemma lap_second (f : Scalar) (x : Point) : laplacian f x = trace (spatialHess f x) := by
  simp [laplacian,spatialHess,Matrix.trace,Fin.sum_univ_three]

variable {f : Scalar}

lemma gradient_along (hf : ContDiff ℝ 2 f) {γ : ℝ → Point} {v : Point} {t : ℝ}
    (h : HasDerivAt γ v t) :
    HasDerivAt (gradient f ∘ γ) (spatialHess f (γ t) *ᵥ v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hd := (partial_smooth hf i).differentiable (by decide) (γ t)
  apply (hd.hasFDerivAt.comp_hasDerivAt t h).congr_deriv
  exact derivative_dot hd v

namespace Motion

variable (R : Motion)

lemma act_along {γ : ℝ → Point} {v : Point} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (R.act ∘ γ) (R.O *ᵥ v) t :=
  (Vec.mul R.O h).add_const R.t

lemma second_act (hf : ContDiff ℝ 2 f) (x : Point) :
    spatialHess (f ∘ R.act) x = R.Oᵀ * spatialHess f (R.act x) * R.O := by
  ext i j
  have h := hasDerivAt_update x j (x j)
  have h₁ := gradient_along (hf.comp R.smooth) h
  have h₂ := Vec.mul R.Oᵀ (gradient_along hf (R.act_along h))
  have he : gradient (f ∘ R.act) = fun y => R.Oᵀ *ᵥ gradient f (R.act y) := funext (R.grad hf)
  rw [he,Function.update_eq_self] at h₁
  rw [Function.comp_apply,Function.update_eq_self,mulVec_mulVec,mulVec_mulVec] at h₂
  have hh := congrFun (h₁.unique h₂) i
  simpa using hh

lemma lap (hf : ContDiff ℝ 2 f) (x : Point) :
    laplacian (f ∘ R.act) x = laplacian f (R.act x) := by
  rw [lap_second,lap_second,R.second_act hf,trace_mul_cycle,R.orth,one_mul]

lemma caloric {u : ℝ → Scalar} (hu : Caloric u) :
    Caloric (fun t => u t ∘ R.act) := by
  refine ⟨fun t => (hu.1 t).comp R.smooth,fun t x => ?_⟩
  rw [R.lap (hu.1 t)]
  exact hu.2 t (R.act x)


def transport : Point ≃ₗ[ℝ] Point where
  toFun v := R.Oᵀ *ᵥ v
  invFun v := R.O *ᵥ v
  left_inv v := by simp only [mulVec_mulVec,R.orth,one_mulVec]
  right_inv v := by simp only [mulVec_mulVec,mul_eq_one_comm.mp R.orth,one_mulVec]
  map_add' := mulVec_add _
  map_smul' a v := mulVec_smul _ _ _

lemma spanning {u : ℝ → Scalar} (hu : Caloric u) {I : Set ℝ} {p : Point}
    (hs : Spanning u I (R.act p)) :
    Spanning (fun t => u t ∘ R.act) I p := by
  let W := (fun t => gradient (u t) (R.act p)) '' I
  have he : (fun t => gradient (u t ∘ R.act) p) '' I = R.transport.toLinearMap '' W := by
    simp only [W,image_image]
    exact congrArg (fun f : ℝ → Point => f '' I) (funext fun t => R.grad (hu.1 t) p)
  unfold Spanning
  rw [he,← Submodule.map_span,R.transport.finrank_map_eq]
  exact hs

end Motion
end Quadratic
end Heat.Flows
