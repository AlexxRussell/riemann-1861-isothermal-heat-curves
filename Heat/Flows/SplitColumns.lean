module

public import Heat.Flows.SplitColumnIff

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

open FiniteHeat

variable {B : Set Point} {I : Set ℝ} {f g : Scalar} {u : ℝ → Scalar} {E : Point → Point → Prop}
    {a b : ℝ → ℝ} {c d k s : ℝ} {W V : ℝ → ℝ → ℝ}


lemma fst_image (f g : Scalar) (B : Set Point) : proj 0 (pair f g '' B) = f '' B := by
  rw [proj,image_image]
  rfl

lemma snd_image (f g : Scalar) (B : Set Point) : proj 1 (pair f g '' B) = g '' B := by
  rw [proj,image_image]
  rfl

lemma domain {D : Point} {A : Labels → Point} (hm : Model f g c d D A)
    (ho : IsOpen B) (hc : Convex ℝ B) (hr : ∀ z ∈ B, regular f g z) :
    IsOpen (pair f g '' B) ∧ IsPreconnected (pair f g '' B) :=
  ⟨labels_open ho (fun _ _ => hm.first.smooth.contDiffAt)
    (fun _ _ => hm.second.smooth.contDiffAt) hr,
    hc.isPreconnected.image _ (fun _ hx => ((pair_analytic hm) _ hx).continuousAt.continuousWithinAt)⟩

/-- In the affine case there are two independent one-dimensional heats.
The coordinate multiplying the second heat translates by d times t. -/
def Columns (B : Set Point) (I : Set ℝ) (u : ℝ → Scalar) (f g : Scalar)
    (a : ℝ → ℝ) (c e d : ℝ) : Prop :=
  ∃ W V, HeatOn (f '' B) I a c W ∧ HeatOn (f '' B) I a e V ∧
    ∀ t ∈ I, ∀ x ∈ B, u t x = W t (f x) + (g x + d*t) * V t (f x)

lemma column_eval (t : ℝ) (x : Point) :
    pull f g (column d W V) t x = W t (f x) + (g x + d*t) * V t (f x) := by
  simp only [pull,column,affine,adjust,Function.comp_apply,pair,Matrix.cons_val]
  ring

theorem columns (hm : Model f g c d last (col a k)) (hd : d*k = 0)
    (ho : IsOpen B) (hc : Convex ℝ B) (hr : ∀ z ∈ B, regular f g z)
    (hv : ∀ x ∈ B, globalRank f g B x = 2) (he : Six.Pencil.Fits B f g E) (hi : IsOpen I) :
    solves B E I u ↔ Columns B I u f g a c (c+2*k) d := by
  obtain ⟨hO,hC⟩ := domain hm ho hc hr
  rw [reduction hm ho hc hr hv he hi]
  constructor
  · rintro ⟨F,hF,hq,hu⟩
    obtain ⟨W,V,hW,hV,hw⟩ := (column_iff hO hC hi hd).mp ⟨hF,hq⟩
    rw [fst_image] at hW hV
    refine ⟨W,V,hW,hV,fun t ht x hx => ?_⟩
    exact (hu t ht hx).trans ((hw t ht (mem_image_of_mem _ hx)).trans (column_eval t x))
  rintro ⟨W,V,hW,hV,hu⟩
  rw [←fst_image f g] at hW hV
  obtain ⟨hF,hq⟩ := (column_iff (F := column d W V) hO hC hi hd).mpr
    ⟨W,V,hW,hV,fun _ _ _ _ => rfl⟩
  exact ⟨_,hF,hq,fun t ht x hx => (hu t ht x hx).trans (column_eval t x).symm⟩

end Split
end Heat.Flows
