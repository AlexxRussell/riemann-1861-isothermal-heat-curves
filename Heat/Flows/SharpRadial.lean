module

public import Heat.Flows.SharpScalar
public import Heat.Flows.SharpDefinite

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


/-- No analyticity hypothesis is required on these scalar radial heats,
and the argument works for the actual set of observed squared radii. -/
structure RadialHeat (J I : Set ℝ) (W : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ t ∈ I, ∀ y ∈ J, ContDiffAt ℝ 1 (Function.uncurry W) (t,y)
  space : ∀ t ∈ I, ∀ y ∈ J, ContDiffAt ℝ 2 (W t) y
  heat : ∀ t ∈ I, ∀ y ∈ J, HasDerivAt (fun s => W s y)
    (4*y*deriv (deriv (W t)) y + 4*deriv (W t) y) t

theorem all_radial {W : ℝ → ℝ → ℝ}
    (ho : IsOpen B) (hi : IsOpen I) (he : Six.Pencil.Fits B f (Y (-1)) E)
    (hw : RadialHeat (Y (-1) '' B) I W) :
    solves B E I (fun t => W t ∘ Y (-1)) := by
  have h := radial ho f
  have hh : CaloricOn B I (fun t => W t ∘ Y (-1)) := by
    intro t ht x hx
    have hy := mem_image_of_mem (Y (-1)) hx
    have hs := hw.space t ht _ hy
    refine ⟨hs.comp x (h.ana x).contDiffAt,?_⟩
    exact (hw.heat t ht _ hy).congr_deriv
      (by rw [scalar_lap (h.ana x).contDiffAt hs,h.square,h.lap])
  refine ⟨hh.classical ho hi ?_,?_⟩
  · intro t ht x hx
    have hv : ContDiffAt ℝ 1 (fun p : ℝ × Point => (p.1,Y (-1) p.2)) (t,x) :=
      contDiffAt_fst.prodMk ((h.ana x).contDiffAt.comp (t,x) contDiffAt_snd)
    exact (hw.smooth _ ht _ (mem_image_of_mem _ hx)).comp (t,x) hv
  intro t _ x hx y hy hxy
  exact congrArg (W t) (pair_eq_iff.mp (he.upper x hx y hy hxy)).2

def offAxes (x : Point) := x 0*x 1 ≠ 0 ∨ x 0*x 2 ≠ 0 ∨ x 1*x 2 ≠ 0

lemma submersion_iff :
    regular (X 1 2) (Y (-1)) x ↔ offAxes x := by
  change Helmholtz.tangent _ _ _ ≠ 0 ↔ _
  rw [tangent_eq]
  have hv (v : Point) : v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 :=
    ⟨fun h => by simp [h],fun h => three_coords h.1 h.2.1 h.2.2⟩
  simp [hv,offAxes]
  tauto

lemma indefinite_jac (hx : x ∈ ball 0 4) : jac 1 2 (-1) 3 121 x ≠ 0 := by
  have h := hx.2
  simp at h
  have he : jac 1 2 (-1) 3 121 x = -60*X 1 2 x -18*Y (-1) x-16*121 := by
    unfold jac U V
    ring
  rw [he]
  unfold X Y D.y
  nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]

end Sharp
end Heat.Flows
