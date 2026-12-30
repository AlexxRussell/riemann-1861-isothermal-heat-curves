module

public import Heat.Flows.AvoidPatch
public import Heat.Flows.FixedAtlas

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}

open Avoid

variable {a b : Scalar} {p v : Point} {d k : ℕ}


abbrev Data (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop) :=
  ↥(compatible ho hi E)

def probe (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop) (p v : Point) :
    Data ho hi E →ₗ[ℝ] (I → ℝ) where
  toFun F t := (fun i => recover (F.val [i]) t p) ⬝ᵥ v
  map_add' F G := by
    funext t
    by_cases hp : p ∈ B
    · simp only [Pi.add_apply,Submodule.coe_add,recover_mem _ t.property hp]
      exact add_dotProduct (fun i => F.val [i] (t,⟨p,hp⟩)) (fun i => G.val [i] (t,⟨p,hp⟩)) v
    simp [recover,hp,dotProduct]
  map_smul' c F := by
    funext t
    by_cases hp : p ∈ B
    · simp only [Pi.smul_apply,Submodule.coe_smul,RingHom.id_apply,recover_mem _ t.property hp]
      exact smul_dotProduct c (fun i => F.val [i] (t,⟨p,hp⟩)) v
    simp [recover,hp,dotProduct]

def field (F : Data ho hi E) : ℝ → Scalar := recover (F.val [])

theorem equation (F : Data ho hi E) : Equations E F.val := F.property

theorem solves_field (F : Data ho hi E) : solves B E I (field F) :=
  (equation F).solution ho hi

theorem probe_signal (F : Data ho hi E) (hp : p ∈ B) (v : Point) :
    probe ho hi E p v F = Fixed.signal (field F) I p v := by
  funext t
  exact congrArg (fun w => w ⬝ᵥ v) (funext fun i => ((equation F).coord [] t.property hp i).symm)

lemma probe_recorded (F : Data ho hi E) (h : Recorded F.val u) (hp : p ∈ B) (v : Point) :
    probe ho hi E p v F = Fixed.signal u I p v := by
  funext t
  exact congrArg (fun w => w ⬝ᵥ v) (funext fun i => h [i] t t.property hp)

theorem probe_range (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop)
    (hp : p ∈ B) (v : Point) :
    LinearMap.range (probe ho hi E p v) = Fixed.traces B E I p v := by
  apply le_antisymm
  · rintro _ ⟨F,rfl⟩
    rw [probe_signal F hp]
    exact Fixed.trace_mem (solves_field F) _ _
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨G,hg⟩ := exists_record ho hi hu.1
  exact ⟨⟨G,hg.implies ho hi hu⟩,probe_recorded _ hg hp v⟩

end JetSpace
end Heat.Flows
