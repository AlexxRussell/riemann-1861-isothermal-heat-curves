module

public import Heat.Flows.JetMaps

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

def globalMap (h : respects B E R) (hs : Dense s) (w : F.Weight) :
    restrictions (F.synth w) s →L[ℝ] compatible ho hi E :=
  (F.synth w ∘L (restrictions (F.synth w) s).subtypeL).codRestrict _ fun z =>
    (global_iff h F hs _).mpr ⟨w,z.val,z.property,rfl⟩

/-- Every countable set of solutions belongs to the image of one
weight. In particular that weight may be chosen with dense image in
the topology of compact convergence of all space and time derivatives. -/
theorem dense_image (h : respects B E R) (hs : Dense s) :
    ∃ w : F.Weight, DenseRange (globalMap F h hs w) := by
  let d := denseSeq ↥(compatible ho hi E)
  have hd (j : ℕ) : Equations E (d j).val := (d j).property
  obtain ⟨w,hw⟩ := F.simultaneous (fun j => (d j).val) fun j => admits h (hd j)
  refine ⟨w,Dense.mono ?_ (denseRange_denseSeq _)⟩
  rintro _ ⟨j,rfl⟩
  obtain ⟨z,hz⟩ := hw j
  have hz' : z ∈ restrictions (F.synth w) s :=
    (restrict_iff _ _ hs z).mpr (by rw [hz]; exact (hd j).desc)
  exact ⟨⟨z,hz'⟩,Subtype.ext hz⟩

/-- The same family works for every system of further identifications.
Take the first relation empty to start with all classical heat solutions.
The second relation can impose full fibres or only their connected parts. -/
theorem parametrization (ho : IsOpen B) (hi : IsOpen I) (R : Point → Point → Prop) :
    ∃ F : Frames ho hi R,
      (∀ u, solves B R I u ↔ ∃ (w : F.Weight) (z : Domain), slice F w z = onDomain B I u) ∧
      ∀ E : Point → Point → Prop, ∀ h : respects B E R,
        ∃ s : Set (Graph B I E), s.Countable ∧ ∃ hs : Dense s,
          (∀ w : F.Weight, IsClosed (restrictions (F.synth w) s : Set Domain)) ∧
          (∀ (w : F.Weight) (z : Domain), z ∈ restrictions (F.synth w) s ↔
            ∀ p ∈ s, ⟪(difference (F.synth w) p).adjoint 1,z⟫ = 0) ∧
          (∀ u, solves B E I u ↔ ∃ (w : F.Weight) (z : Domain),
            z ∈ restrictions (F.synth w) s ∧ slice F w z = onDomain B I u) ∧
          ∃ w : F.Weight, DenseRange (globalMap F h hs w) := by
  obtain ⟨F⟩ := frames ho hi R
  refine ⟨F,fun _ => local_iff F,fun E h => ?_⟩
  obtain ⟨s,hc,hs⟩ := tests B I E
  exact ⟨s,hc,hs,fun _ => restricted_closed _ _,fun _ => orthogonal _ _,
    fun _ => classical_iff F h hs,dense_image F h hs⟩

end JetSpace
end Heat.Flows
