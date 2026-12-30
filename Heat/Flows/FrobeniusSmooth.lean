module

public import Heat.Flows.FrobeniusJoint
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Analytic.Constructions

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


variable {u : ℝ → ℝ → E}

theorem Horizontal.smooth [CompleteSpace E] (h : Horizontal J K A B u)
    (ha : AnalyticOnNhd ℝ (Function.uncurry A) (J.inner ×ˢ K.inner))
    (hb : AnalyticOnNhd ℝ (Function.uncurry B) (J.inner ×ˢ K.inner))
    (hx : x ∈ J.inner) (hy : y ∈ K.inner) (k : ℕ) :
    ContDiffAt ℝ k (Function.uncurry u) (x,y) := by
  have ho := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    (show (x,y) ∈ J.inner ×ˢ K.inner from ⟨hx,hy⟩)
  induction k with
  | zero =>
    exact contDiffAt_zero.mpr ⟨_,ho,fun z hz => (h.cont z.1 hz.1 z.2 hz.2).continuousWithinAt⟩
  | succ k ih =>
    rw [Nat.cast_succ]
    let F := Function.uncurry u
    refine contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun z => differential (A z.1 z.2 (F z)) (B z.1 z.2 (F z)),⟨_,ho,?_⟩,?_⟩
    · intro z hz
      exact h.joint hz.1 hz.2 (ha z hz).continuousAt
    exact (contDiffAt_const.smulRight
      (((ha (x,y) ⟨hx,hy⟩).contDiffAt (n := k)).clm_apply ih)).add
        (contDiffAt_const.smulRight (((hb (x,y) ⟨hx,hy⟩).contDiffAt (n := k)).clm_apply ih))

theorem Horizontal.unique {v : ℝ → ℝ → E} {Ay Bx : ℝ → ℝ → E →L[ℝ] E}
    (h : Square J K A B Ay Bx) (hu : Horizontal J K A B u) (hv : Horizontal J K A B v)
    (hx : x ∈ J.inner) (hy : y ∈ K.inner) (he : u x y = v x y) :
    ∀ r ∈ J.inner, ∀ s ∈ K.inner, u r s = v r s := by
  have hl := J.unique (f := fun t => u t y) (g := fun t => v t y)
    (h.horiz (K.inner_subset hy)) hx (fun _ ht => hu.left _ ht _ hy)
      (fun _ ht => hv.left _ ht _ hy) he
  intro r hr s hs
  exact K.unique (h.vert (J.inner_subset hr)) hy (hu.right _ hr) (hv.right _ hr) (hl hr) hs

end Frobenius
end Heat.Flows
