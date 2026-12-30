module

public import Heat.Flows.JetFamily

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}

open scoped RealInnerProductSpace
open Series


variable {R : Point → Point → Prop} (F : Frames ho hi R)
    {s : Set (Graph B I E)}

def slice (w : F.Weight) : Domain →L[ℝ] (I → B → ℝ) :=
  ContinuousLinearMap.pi fun t => ContinuousLinearMap.pi fun x =>
    value (t,x) ∘L F.synth w

theorem local_iff :
    solves B R I u ↔ ∃ (w : F.Weight) (z : Domain), slice F w z = onDomain B I u := by
  constructor
  · intro hu
    obtain ⟨G,hg⟩ := exists_record ho hi hu.1
    obtain ⟨w,z,rfl⟩ := (F.cover G).mp (hg.implies ho hi hu)
    refine ⟨w,z,funext fun t => funext fun x => ?_⟩
    exact (recover_mem _ t.property x.property).symm.trans (hg [] _ t.property x.property)
  rintro ⟨w,z,hz⟩
  apply (Fields.mem_iff (ho := ho) (hi := hi)).mp
  have h := (apply_equations F w z).solution ho hi
  refine ⟨_,h,?_⟩
  rw [←hz]
  exact funext fun t => funext fun x => recover_mem _ t.property x.property

theorem classical_iff (h : respects B E R) (hs : Dense s) :
    solves B E I u ↔ ∃ (w : F.Weight) (z : Domain),
      z ∈ restrictions (F.synth w) s ∧ slice F w z = onDomain B I u := by
  constructor
  · intro hu
    obtain ⟨G,hg⟩ := exists_record ho hi hu.1
    obtain ⟨w,z,hz,rfl⟩ := (global_iff h F hs G).mp (hg.implies ho hi hu)
    refine ⟨w,z,hz,funext fun t => funext fun x => ?_⟩
    exact (recover_mem _ t.property x.property).symm.trans (hg [] _ t.property x.property)
  rintro ⟨w,z,hz,he⟩
  have hg := (global_iff h F hs _).mpr ⟨w,z,hz,rfl⟩
  apply (Fields.mem_iff (ho := ho) (hi := hi)).mp
  refine ⟨_,hg.solution ho hi,?_⟩
  rw [←he]
  exact funext fun t => funext fun x => recover_mem _ t.property x.property

theorem simultaneous (h : respects B E R) (hs : Dense s)
    (v : ℕ → ℝ → Scalar) (hv : ∀ j, solves B E I (v j)) :
    ∃ w : F.Weight, ∀ j, ∃ z : Domain,
      z ∈ restrictions (F.synth w) s ∧ Recorded (F.synth w z) (v j) := by
  choose G hg using fun j => exists_record ho hi (hv j).1
  have he (j : ℕ) := (hg j).implies ho hi (hv j)
  obtain ⟨w,hw⟩ := F.simultaneous G fun j => admits h (he j)
  refine ⟨w,fun j => ?_⟩
  obtain ⟨z,hz⟩ := hw j
  refine ⟨z,(restrict_iff _ _ hs z).mpr ?_,by rw [hz]; exact hg j⟩
  rw [hz]
  exact (he j).desc

end JetSpace
end Heat.Flows
