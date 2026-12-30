module

public import Heat.Flows.FrobeniusPair
public import Heat.Flows.FrobeniusAction
public import Heat.Flows.FrobeniusOperator

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {J K : Segment} {x y : ℝ} {A B : ℝ → ℝ → E →L[ℝ] E}


/-- Joint continuity on a closed rectangle, plus a specified continuous
first derivative in the horizontal coordinate. -/
structure Family (J K : Segment) (f g : ℝ → ℝ → E) : Prop where
  value : Continuous (fun z : ↥K.whole × ↥J.whole => f z.2 z.1)
  slope : Continuous (fun z : ↥K.whole × ↥J.whole => g z.2 z.1)
  deriv : ∀ y ∈ K.whole, ∀ x ∈ J.inner, HasDerivAt (fun t => f t y) (g x y) x

namespace Family
variable {f g : ℝ → ℝ → E} (h : Family J K f g)

omit [NormedSpace ℝ E] in
lemma along (hf : Continuous (fun z : ↥K.whole × ↥J.whole => f z.2 z.1))
    (hy : y ∈ K.whole) : ContinuousOn (fun t => f t y) J.whole :=
  continuousOn_iff_continuous_domRestrict.mpr (hf.comp
    ((continuous_const (y := (⟨y,hy⟩ : ↥K.whole))).prodMk continuous_id))

def sectionAt (y : ↥K.whole) : J.space E :=
  J.ofPair (fun x => f x y) (fun x => g x y) (along h.value y.property)
    (along h.slope y.property) (h.deriv y y.property)

def path (y : ℝ) : J.space E := h.sectionAt (K.clip y)

lemma continuous_path : Continuous h.path :=
  (J.continuous_family h.sectionAt h.value h.slope).comp K.clip_cont

lemma value_at (hx : x ∈ J.whole) (hy : y ∈ K.whole) :
    J.get x (h.path y) = f x y := by
  change f (J.clip x) (K.clip y) = _
  rw [J.inside hx,K.inside hy]

lemma slope_at (hx : x ∈ J.whole) (hy : y ∈ K.whole) :
    J.slope x (h.path y) = g x y := by
  change g (J.clip x) (K.clip y) = _
  rw [J.inside hx,K.inside hy]

end Family

end Frobenius
end Heat.Flows
