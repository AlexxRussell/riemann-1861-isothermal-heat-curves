module

public import Heat.Flows.FrobeniusFlat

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


variable {u : ℝ → ℝ → E}

def solution (u : ℝ → ℝ → E) : Labels → E := Function.uncurry u ∘ coords

def Parallel (C D : Labels → E →L[ℝ] E) (z : Labels) (f : Labels → E) :=
  (∀ k : ℕ, ContDiffAt ℝ k f z) ∧
  fderiv ℝ f z e₁ = C z (f z) ∧ fderiv ℝ f z e₂ = D z (f z)

lemma on_box (h : ∀ x ∈ J.whole, ∀ y ∈ K.whole, AnalyticAt ℝ C (place x y)) :
    AnalyticOnNhd ℝ (Function.uncurry (along C)) (J.inner ×ˢ K.inner) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have ha : AnalyticAt ℝ C (coords.symm (x,y)) :=
    h x (J.inner_subset hx) y (K.inner_subset hy)
  exact ha.comp (coords.symm.toContinuousLinearMap.analyticAt _)

lemma to_parallel [CompleteSpace E] (h : ∀ x ∈ J.whole, ∀ y ∈ K.whole, Regular C D (place x y))
    (hu : Horizontal J K (along C) (along D) u) (hq : q ∈ box J K) :
    Parallel C D q (solution u) := by
  have hc := on_box (C := C) (J := J) (K := K) fun _ hr _ hs => (h _ hr _ hs).1
  have hd := on_box (C := D) (J := J) (K := K) fun _ hr _ hs => (h _ hr _ hs).2
  have ha := hu.joint hq.1 hq.2 (hc (coords q) hq).continuousAt
  have hh := ha.comp q coords.toContinuousLinearMap.hasFDerivAt
  refine ⟨fun k => (hu.smooth hc hd hq.1 hq.2 k).comp q
    coords.toContinuousLinearMap.contDiff.contDiffAt,?_⟩
  have he : fderiv ℝ (solution u) q =
      (differential (C q (solution u q)) (D q (solution u q))).comp
        coords.toContinuousLinearMap := by
    unfold along at hh
    have hz : place (coords q).1 (coords q).2 = q := place_coords _
    rw [hz] at hh
    exact hh.fderiv
  rw [he]
  change (1:ℝ) • C q (solution u q) + (0:ℝ) • D q (solution u q) = _ ∧
    (0:ℝ) • C q (solution u q) + (1:ℝ) • D q (solution u q) = _
  simp

end Frobenius
end Heat.Flows
