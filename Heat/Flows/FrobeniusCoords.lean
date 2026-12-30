module

public import Heat.Flows.FrobeniusSmooth
public import Heat.Flows.Bivariate
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {J K : Segment} {p q : Labels} {x y : ℝ} {C D : Labels → E →L[ℝ] E}


def coords : Labels ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ

def place (x y : ℝ) := coords.symm (x,y)

lemma place_coords (p : Labels) : place (p 0) (p 1) = p := coords.symm_apply_apply p

lemma place_x (x y : ℝ) : HasDerivAt (fun r => place r y) e₁ x := by
  have h := coords.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  exact h

lemma place_y (x y : ℝ) : HasDerivAt (place x) e₂ y := by
  have h := coords.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  exact h

def box (J K : Segment) : Set Labels := coords ⁻¹' (J.inner ×ˢ K.inner)

lemma box_open (J K : Segment) : IsOpen (box J K) :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage coords.continuous

lemma segment_in {V : Set ℝ} (h : V ∈ 𝓝 x) :
    ∃ J : Segment, x ∈ J.inner ∧ J.whole ⊆ V := by
  obtain ⟨a,b,ha,ha',hs⟩ := exists_Icc_mem_subset_of_mem_nhds h
  exact ⟨⟨a,b,ha.1.trans ha.2⟩,by simpa only [Segment.inner,← interior_Icc]
    using mem_interior_iff_mem_nhds.mpr ha',hs⟩

lemma rectangle {P : Labels → Prop} (h : ∀ᶠ z in 𝓝 p, P z) :
    ∃ J K : Segment, p ∈ box J K ∧ ∀ r ∈ J.whole, ∀ s ∈ K.whole, P (place r s) := by
  have he : ∀ᶠ z in 𝓝 (coords p), P (coords.symm z) :=
    coords.symm.continuous.continuousAt.eventually (by rwa [coords.symm_apply_apply])
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨J,hp,hJ⟩ := segment_in hU
  obtain ⟨K,hq,hK⟩ := segment_in hV
  exact ⟨J,K,⟨hp,hq⟩,fun r hr s hs => hUV (show (r,s) ∈ U ×ˢ V from ⟨hJ hr,hK hs⟩)⟩

end Frobenius
end Heat.Flows
