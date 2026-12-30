module

public import Heat.Flows.ShearSpatialAnalytic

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
variable {A : Labels → Point} {W V : Labels → Labels}

namespace Vertical
variable (h : LineChart B r s A vertical W V)
include h

lemma separate (hx : o ∈ B) : Snapshot.Distinct r s B o := by
  obtain ⟨y,hy,hn⟩ := different h Subset.rfl h.dom hx
  have hb := (on_arc hy).1
  have hs : gram r s y 0 = gram r s o 0 := by
    rw [(line h hb).1,(line h hx).1,pair_eq_iff.mpr (on_arc hy).2]
    simp [Split.last]
  refine ⟨y,hy,?_⟩
  rintro ⟨k,hk⟩
  have h₀ : gram r s o 0 ≠ 0 := dot_ne (first_ne h hx)
  have he : k * gram r s o 0 = gram r s o 0 :=
    (congrFun hk 0).symm.trans hs
  have hk' := mul_right_cancel₀ h₀ (he.trans (one_mul _).symm)
  rw [hk',one_smul] at hk
  exact hn (congrFun hk 2)

end Vertical

end Spatial

end Moving
end Heat.Flows
