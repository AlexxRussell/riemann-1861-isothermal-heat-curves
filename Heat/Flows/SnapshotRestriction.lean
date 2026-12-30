module

public import Heat.Flows.SnapshotProportion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {y z : Point} {t s : ℝ}

variable {A H : Labels → Point} {W : Labels → Labels} {E : Point → Point → Prop}

open FiniteHeat Reduced
variable {T : Set Point}


lemma Transfer.fits (h : Transfer B U a b f g) (hs : T ⊆ U)
    (he : Six.Pencil.Fits T a b E) : Six.Pencil.Fits T f g E := by
  have hh := h T hs _ Six.Pencil.Fits.full
  refine ⟨?_,fun y hy z hz e => hh.upper y hy z hz (he.upper y hy z hz e)⟩
  intro y hy z hz hyz
  apply he.lower y hy z hz
  have sub : arc f g T y ⊆ arc a b T y := by
    apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_arc f g hy)
    intro x hx
    have ht := (on_arc hx).1
    exact ⟨ht,pair_eq_iff.mp (hh.lower y hy x ht hx).symm⟩
  exact sub hyz

lemma Transfer.rich (h : Transfer B U a b f g) (hs : U ⊆ B)
    (hr : Flat.Rich U f g p) : Flat.Rich B a b p := by
  obtain ⟨V,hv,ho,hp,hh⟩ := hr
  exact ⟨V,hv.trans hs,ho,hp,fun _ ht hi hc hx _ he =>
    hh _ ht hi hc hx _ (h.fits (ht.trans hv) he)⟩

namespace Local
variable (l : Local B U a b f g A H W p)
include l

theorem finite (ho : IsOpen T) (hc : IsPreconnected T)
    (hx : p ∈ T) (he : Six.Pencil.Fits T a b E) (hd : 0 < disc (H (pair f g p)))
    (hr : ¬ flat (remainder A H W 0 (pair f g p))) :
    FiniteDimensional ℝ (core ho E) ∧ Module.finrank ℝ (core ho E) ≤ 6 := by
  have hu := ho.inter l.pencil.chart.dom
  have hb : Six.Pencil.Fits (T ∩ U) a b E :=
    ⟨fun y hy z hz e => he.lower y hy.1 z hz.1 (arc_subset inter_subset_left hy e),
      fun y hy z hz e => he.upper y hy.1 z hz.1 e⟩
  have hf := l.transfer.fits inter_subset_right hb
  have hh : Patch T (T ∩ U) E f g A H W 0 :=
    ⟨Flat.shrink l.pencil.chart hu inter_subset_right,inter_subset_left,hf.lower⟩
  have hp := mem_image_of_mem (pair f g) l.mark
  exact hh.definite (mem_image_of_mem (pair f g) (show p ∈ T ∩ U from ⟨hx,l.mark⟩))
    ho hc (l.pencil.base _ hp) (l.pencil.line _ hp) (l.pencil.drift _ hp) analyticAt_const
    (sub_pos.mp hd) hr

end Local

end Snapshot
end Heat.Flows
