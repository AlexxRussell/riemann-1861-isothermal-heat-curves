module

public import Heat.Flows.JetSpace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}


variable (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop)

def read : compatible ho hi E →ₗ[ℝ] Fields.space ho hi E where
  toFun F := Fields.asField ho hi
    ((show Equations E F.val from F.property).solution ho hi)
  map_add' F G := by
    apply Subtype.ext
    funext t x
    change recover ((F.val+G.val) []) t x = recover (F.val []) t x + recover (G.val []) t x
    rw [recover_mem _ t.property x.property,recover_mem _ t.property x.property,
      recover_mem _ t.property x.property]
    rfl
  map_smul' c F := by
    apply Subtype.ext
    funext t x
    change recover ((c • F.val) []) t x = c • recover (F.val []) t x
    rw [recover_mem _ t.property x.property,recover_mem _ t.property x.property]
    rfl

theorem bijective : Function.Bijective (read ho hi E) := by
  constructor
  · intro F G he
    have hF : Equations E F.val := F.property
    have hG : Equations E G.val := G.property
    have hh (t : I) : recover (F.val []) t = recover (G.val []) t := by
      funext y
      by_cases hy : y ∈ B
      · exact congrFun (congrFun (congrArg Subtype.val he) t) ⟨y,hy⟩
      simp [recover,hy]
    have hr (l : Word) (t : I) :
        spatialJet l (recover (F.val [])) t = spatialJet l (recover (G.val [])) t := by
      induction l with
      | nil => exact hh t
      | cons i l ih => exact congrArg (coordinate i) ih
    apply Subtype.ext
    funext l
    apply ContinuousMap.ext
    rintro ⟨t,x⟩
    rw [←recover_mem _ t.property x.property,←recover_mem _ t.property x.property,
      hF.recorded ho l _ t.property x.property,hG.recorded ho l _ t.property x.property,hr l t]
  intro f
  obtain ⟨u,hu,rfl⟩ := Fields.represent f
  obtain ⟨F,hF⟩ := exists_record ho hi hu.1
  refine ⟨⟨F,hF.implies ho hi hu⟩,Subtype.ext ?_⟩
  funext t x
  exact hF [] _ t.property x.property

/-- The solution space with the topology of local uniform convergence
of all spatial jets. Time derivatives are supplied by the heat law. -/
def equiv : compatible ho hi E ≃ₗ[ℝ] Fields.space ho hi E :=
  LinearEquiv.ofBijective _ (bijective ho hi E)

theorem classification :
    Nonempty (compatible ho hi E ≃ₗ[ℝ] Fields.space ho hi E) ∧
    IsClosed (compatible ho hi E : Set (Ambient B I)) ∧
    SecondCountableTopology ↥(compatible ho hi E) ∧
    CompleteSpace ↥(compatible ho hi E) ∧ BaireSpace ↥(compatible ho hi E) :=
  ⟨⟨equiv ho hi E⟩,closed ho hi E,secondCountable,complete,baire⟩

end JetSpace
end Heat.Flows
