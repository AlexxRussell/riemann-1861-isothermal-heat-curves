module

public import Heat.Flows.FrobeniusCoords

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


def left (C : Labels → E →L[ℝ] E) (q : Labels) := fderiv ℝ C q e₁
def right (C : Labels → E →L[ℝ] E) (q : Labels) := fderiv ℝ C q e₂

structure Flat (C D : Labels → E →L[ℝ] E) (q : Labels) : Prop where
  first : AnalyticAt ℝ C q
  second : AnalyticAt ℝ D q
  compatible : ∀ z : E, left D q z + D q (C q z) = right C q z + C q (D q z)

def Regular (C D : Labels → E →L[ℝ] E) (q : Labels) :=
  AnalyticAt ℝ C q ∧ AnalyticAt ℝ D q

lemma Flat.regular (h : Flat C D q) : Regular C D q := ⟨h.first,h.second⟩

def along (C : Labels → E →L[ℝ] E) (x y : ℝ) := C (place x y)

omit [NormedSpace ℝ E] in
lemma regular_along {f : Labels → E} (hf : ∀ x ∈ J.whole, ∀ y ∈ K.whole,
    ContinuousAt f (place x y)) :
    Continuous (fun z : ↥J.whole × ↥K.whole => f (place z.1 z.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have h : Continuous (fun z : ↥J.whole × ↥K.whole => place z.1 z.2) :=
    coords.symm.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  exact (hf _ z.1.property _ z.2.property).comp
    (f := fun u : ↥J.whole × ↥K.whole => place u.1 u.2) (x := z) h.continuousAt

theorem square [CompleteSpace E] (h : ∀ x ∈ J.whole, ∀ y ∈ K.whole, Regular C D (place x y)) :
    Square J K (along C) (along D) (along (right C)) (along (left D)) := by
  refine ⟨⟨regular_along (f := C) fun _ hr _ hs => (h _ hr _ hs).1.continuousAt,?_,?_⟩,
    ⟨?_,?_,?_⟩⟩
  · exact regular_along (f := right C) fun _ hr _ hs =>
      (h _ hr _ hs).1.fderiv.continuousAt.clm_apply continuousAt_const
  · intro r hr s hs
    exact (h r hr s (K.inner_subset hs)).1.differentiableAt.hasFDerivAt.comp_hasDerivAt s
      (place_y r s)
  · exact (regular_along (f := D) (J := J) (K := K) fun _ hr _ hs =>
      (h _ hr _ hs).2.continuousAt).comp continuous_swap
  · exact (regular_along (f := left D) (J := J) (K := K) fun _ hr _ hs =>
      (h _ hr _ hs).2.fderiv.continuousAt.clm_apply continuousAt_const).comp continuous_swap
  · intro s hs r hr
    exact (h r (J.inner_subset hr) s hs).2.differentiableAt.hasFDerivAt.comp_hasDerivAt r
      (place_x r s)

end Frobenius
end Heat.Flows
