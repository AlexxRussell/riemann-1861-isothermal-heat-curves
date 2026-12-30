module

public import Heat.Flows.SeriesResolution

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Series
open scoped lp Pointwise
open TopologicalSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V] [UniformSpace V]
    [IsUniformAddGroup V] [ContinuousSMul ℝ V] [CompleteSpace V] [T2Space V]

variable (M : Submodule ℝ V)

/-- A family of weighted maps into a prescribed closed subspace.
The scale and dictionary belong to the ambient space. All constraints
are applied after decoding a coefficient vector. -/
structure Family where
  S : Scale V
  d : ℕ → V
  dense : DenseRange d
  rows : ∀ w, Resolution (M.comap (decode S d w).toLinearMap)

theorem exists_family (S : Scale V) {d : ℕ → V} (hd : DenseRange d)
    (hm : IsClosed (M : Set V)) : Nonempty (Family M) := by
  refine ⟨⟨S,d,hd,fun w => Classical.choice (resolve _ ?_)⟩⟩
  exact hm.preimage (decode S d w).continuous

theorem build [SecondCountableTopology V] (hm : IsClosed (M : Set V)) :
    Nonempty (Family M) := by
  obtain ⟨S⟩ := has_scale (V := V)
  exact exists_family M S (denseRange_denseSeq _) hm

namespace Family

variable {M} (F : Family M)

abbrev Weight := Index F.S F.d

def synth (w : F.Weight) : Domain →L[ℝ] V :=
  decode F.S F.d w ∘L ((F.rows w).U ∘L (F.rows w).A)

theorem valid (w : F.Weight) (z : Domain) : F.synth w z ∈ M :=
  (((F.rows w).image _).mp ⟨z,rfl⟩).1

theorem exact_image (w : F.Weight) (y : V) :
    y ∈ range (F.synth w) ↔ y ∈ M ∧ ∃ z, finite z ∧ decode F.S F.d w z = y := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨F.valid w z,_,(((F.rows w).image _).mp ⟨z,rfl⟩).2,rfl⟩
  rintro ⟨hy,z,hz,rfl⟩
  obtain ⟨x,hx⟩ := ((F.rows w).image z).mpr ⟨hy,hz⟩
  exact ⟨x,congrArg (decode F.S F.d w) hx⟩

theorem simultaneous (y : ℕ → V) (hy : ∀ j, y j ∈ M) :
    ∃ w : F.Weight, ∀ j, y j ∈ range (F.synth w) := by
  obtain ⟨w,hw⟩ := represent F.S F.d F.dense y
  exact ⟨w,fun j => (F.exact_image w _).mpr ⟨hy j,hw j⟩⟩

theorem cover (y : V) : y ∈ M ↔ ∃ w : F.Weight, ∃ z, F.synth w z = y := by
  constructor
  · intro hy
    obtain ⟨w,hw⟩ := F.simultaneous (fun _ => y) (fun _ => hy)
    exact ⟨w,hw 0⟩
  rintro ⟨w,z,rfl⟩
  exact F.valid w z

end Family

end Series
end Heat.Flows
