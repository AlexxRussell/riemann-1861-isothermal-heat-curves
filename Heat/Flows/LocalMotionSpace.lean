module

public import Heat.Flows.LocalMotionPullback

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

open FiniteHeat
variable {D : Set Point} {E : Point → Point → Prop}

open Fields

def fields (ho : IsOpen B) (hd : R.act ⁻¹' B = D) (hD : IsOpen D)
    (hi : IsOpen I) (E : Point → Point → Prop) :
    space ho hi E →ₗ[ℝ] space hD hi (R.relation E) where
  toFun z := ⟨fun t x => z.val t ⟨R.act x,hd.symm.subset x.property⟩,by
    obtain ⟨u,hu,rfl⟩ := represent z
    exact ⟨_,R.solves_forward ho hi hd hu,rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onto (ho : IsOpen B) (hd : R.act ⁻¹' B = D) (hD : IsOpen D)
    (hi : IsOpen I) (E : Point → Point → Prop) :
    Function.Surjective (R.fields ho hd hD hi E) := by
  intro z
  obtain ⟨v,hv,rfl⟩ := represent z
  refine ⟨asField ho hi (R.back ho hi hd hv),Subtype.ext ?_⟩
  funext t x
  change v t (R.rev.act (R.act x)) = v t x
  rw [R.rev_act]

theorem infinite (ho : IsOpen B) (hd : R.act ⁻¹' B = D) (hD : IsOpen D)
    (hi : IsOpen I) (h : ¬ FiniteDimensional ℝ (space hD hi (R.relation E))) :
    ¬ FiniteDimensional ℝ (space ho hi E) := by
  intro hf
  exact h (Module.Finite.of_surjective _ (R.onto ho hd hD hi E))

end Quadratic.Motion
end Heat.Flows
