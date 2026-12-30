module

public import Heat.Flows.JetGraph
public import Mathlib.Topology.Algebra.UniformConvergence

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


instance ambient_uniform : IsUniformAddGroup (Ambient B I) := by
  let J : C(I × B,ℝ) →+ UniformOnFun (I × B) ℝ {K | IsCompact K} :=
    ⟨⟨ContinuousMap.toUniformOnFunIsCompact,rfl⟩,fun _ _ => rfl⟩
  let : IsUniformAddGroup C(I × B,ℝ) :=
    IsUniformInducing.isUniformAddGroup J
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing
  unfold Ambient
  infer_instance

variable (ho : IsOpen B) (hi : IsOpen I) (R : Point → Point → Prop)

abbrev Frames := Family (compatible ho hi R)

/-- Choose the dictionary in the full space of continuous records,
before imposing any heat or fibre equations. -/
theorem frames : Nonempty (Frames ho hi R) := by
  let : LocallyCompactSpace B := ho.locallyCompactSpace
  let : LocallyCompactSpace I := hi.locallyCompactSpace
  let : SecondCountableTopology (Ambient B I) := by
    unfold Ambient Word
    infer_instance
  exact Series.build (compatible ho hi R) (closed ho hi R)

def respects (B : Set Point) (E R : Point → Point → Prop) :=
  ∀ x ∈ B, ∀ y ∈ B, R x y → E x y

variable {ho hi R}

lemma apply_equations (F : Frames ho hi R) (w : F.Weight) (z : Domain) :
    Equations R (F.synth w z) := F.valid w z

lemma admits (h : respects B E R) {G : Ambient B I} (hg : Equations E G) :
    Equations R G :=
  ⟨hg.dx,hg.dt,fun t ht x hx y hy he => hg.desc t ht x hx y hy (h _ hx _ hy he)⟩

theorem global_iff (h : respects B E R) (F : Frames ho hi R)
    {s : Set (Graph B I E)} (hs : Dense s) (G : Ambient B I) :
    Equations E G ↔
      ∃ (w : F.Weight) (z : Domain), z ∈ restrictions (F.synth w) s ∧ F.synth w z = G := by
  constructor
  · intro hg
    obtain ⟨w,z,rfl⟩ := (F.cover G).mp (admits h hg)
    exact ⟨w,z,(restrict_iff _ _ hs _).mpr hg.desc,rfl⟩
  rintro ⟨w,z,hz,rfl⟩
  have hg := apply_equations F w z
  exact ⟨hg.dx,hg.dt,(restrict_iff _ _ hs _).mp hz⟩

end JetSpace
end Heat.Flows
