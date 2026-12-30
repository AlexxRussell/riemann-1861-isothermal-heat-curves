module

public import Heat.Flows.FrobeniusFamily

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


variable {Ay Bx : ℝ → ℝ → E →L[ℝ] E}

structure Square (J K : Segment) (A B Ay Bx : ℝ → ℝ → E →L[ℝ] E) : Prop where
  horizontal : Family K J (fun y x => A x y) (fun y x => Ay x y)
  vertical : Family J K B Bx

def Compatible (A B Ay Bx : ℝ → ℝ → E →L[ℝ] E) (x y : ℝ) (v : E) :=
  Bx x y v + B x y (A x y v) = Ay x y v + A x y (B x y v)

namespace Square
variable (h : Square J K A B Ay Bx)
include h

lemma horiz (hy : y ∈ K.whole) : ContinuousOn (fun x => A x y) J.whole :=
  continuousOn_iff_continuous_domRestrict.mpr (h.horizontal.value.comp
    (continuous_id.prodMk (continuous_const (y := (⟨y,hy⟩ : ↥K.whole)))))

lemma vert (hx : x ∈ J.whole) : ContinuousOn (B x) K.whole :=
  continuousOn_iff_continuous_domRestrict.mpr (h.vertical.value.comp
    (continuous_id.prodMk (continuous_const (y := (⟨x,hx⟩ : ↥J.whole)))))

lemma column (hx : x ∈ J.whole) : ContinuousOn (A x) K.whole :=
  Family.along (J := K) (K := J) (f := fun y x => A x y) h.horizontal.value hx

variable [CompleteSpace E]

theorem initial (hx : x ∈ J.whole) (hy : y ∈ K.whole) (z : E) :
    ∃ w : J.space E, J.get x w = z ∧
      ∀ t ∈ J.whole, J.slope t w = A t y (J.get t w) := by
  obtain ⟨f,hf,hc,hd⟩ := J.integrate (h.horiz hy) hx z
  let w := J.ofPair f (fun t => A t y (f t)) hc ((h.horiz hy).clm_apply hc) hd
  refine ⟨w,(J.get_ofPair hx).trans hf,?_⟩
  intro t ht
  unfold w
  rw [J.get_ofPair ht,J.slope_ofPair ht]

/-- The vertical equation is solved in a space of pairs consisting
of a function and its horizontal derivative. -/
theorem evolve (hy : y ∈ K.whole) (w : J.space E) :
    ∃ f : ℝ → J.space E, f y = w ∧ ContinuousOn f K.whole ∧
      ∀ t ∈ K.inner, HasDerivAt f (J.lift (h.vertical.path t) (f t)) t := by
  have hc : Continuous (fun s => J.lift (h.vertical.path s)) :=
    (J.lift (E := E)).continuous.comp h.vertical.continuous_path
  exact K.integrate hc.continuousOn hy w

end Square
end Frobenius
end Heat.Flows
