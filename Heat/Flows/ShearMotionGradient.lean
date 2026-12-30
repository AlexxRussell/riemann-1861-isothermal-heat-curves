module

public import Heat.Flows.ShearMotionChart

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

lemma radial (hf : AnalyticAt ℝ f (R.act x)) :
    speed (f ∘ R.act) x = speed f (R.act x) := by
  rw [speed,speed,R.grad_at hf.differentiableAt,R.scalar]

lemma axis (hf : AnalyticAt ℝ f (R.act x)) (he : R.O *ᵥ Motion.north = v) :
    gradient (f ∘ R.act) x 2 = D v f (R.act x) := by
  rw [D_grad v hf,← he,R.grad_at hf.differentiableAt,dotProduct_mulVec,← mulVec_transpose]
  rw [dotProduct,Fin.sum_univ_three]
  simp [Motion.north]

include h in
lemma preserves (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
    (hx : x ∈ R.act ⁻¹' B) :
    gradient (r ∘ R.act) x ⬝ᵥ gradient (s ∘ R.act) x = 0 := by
  rw [R.grad_at (h.first _ hx).differentiableAt,R.grad_at (h.second _ hx).differentiableAt,
    R.scalar,ho _ hx]

end Directed

end Spatial
end Moving
end Heat.Flows
