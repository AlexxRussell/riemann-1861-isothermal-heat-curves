module

public import Heat.Flows.ShearActionFunctions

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

lemma scaling (v : Point) (a : ℝ) (f : Scalar) (o : Point) :
    D (a • v) f o = a * D v f o := map_smul (fderiv ℝ f o) a v

lemma scale (hv : Projects B r s v) {a : ℝ} (ha : a ≠ 0) : Projects B r s (a • v) := by
  refine ⟨smul_ne_zero ha hv.ne,?_,?_,?_⟩
  · obtain ⟨x,hx,hn⟩ := hv.first
    exact ⟨x,hx,by rw [scaling]; exact mul_ne_zero ha hn⟩
  · obtain ⟨x,hx,hn⟩ := hv.second
    exact ⟨x,hx,by rw [scaling]; exact mul_ne_zero ha hn⟩
  intro f hf hb p hp x hx y hy
  rw [scaling,scaling,hv.action _ hf hb p hp x hx y hy]

lemma unit (hv : Projects B r s v) : ∃ w, w ⬝ᵥ w = 1 ∧ Projects B r s w := by
  have hp := dot_pos hv.ne
  have hn := (sqrt_pos.mpr hp).ne'
  refine ⟨(√(v ⬝ᵥ v))⁻¹ • v,?_,hv.scale (inv_ne_zero hn)⟩
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

end Projects
end Spatial
end Moving
end Heat.Flows
