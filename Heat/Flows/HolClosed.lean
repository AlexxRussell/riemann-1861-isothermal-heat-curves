module

public import Heat.Flows.SplitReduction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : X → Y} {D : Y → Y →L[ℝ] ℝ} {x : X} {y : Y}


def closedAt (D : Y → Y →L[ℝ] ℝ) (y : Y) : Prop :=
  DifferentiableAt ℝ D y ∧ ∀ u v, fderiv ℝ D y u v = fderiv ℝ D y v u

def back (φ : X → Y) (D : Y → Y →L[ℝ] ℝ) (x : X) :=
  ((D ∘ φ) x).comp (fderiv ℝ φ x)

lemma pull_closed (h : closedAt D (φ x)) (hp : ContDiffAt ℝ 2 φ x) :
    closedAt (back φ D) x := by
  have ha := hp.differentiableAt (by norm_num)
  have hb := h.1.comp x ha
  have hc := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd : IsSymmSndFDerivAt ℝ φ x := hp.isSymmSndFDerivAt (by norm_num)
  refine ⟨hb.clm_comp hc,fun u v => ?_⟩
  unfold back
  rw [fderiv_clm_comp (c := D ∘ φ) hb hc,fderiv_comp x h.1 ha]
  change D (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) +
      fderiv ℝ D (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) =
    D (φ x) (fderiv ℝ (fderiv ℝ φ) x v u) +
      fderiv ℝ D (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x u)
  rw [hd.eq u v,h.2]

lemma primitive {B : Set X} (ho : IsOpen B) (hc : Convex ℝ B)
    (hd : ∀ x ∈ B, closedAt D (φ x)) (hp : ∀ x ∈ B, ContDiffAt ℝ 2 φ x) :
    ∃ g, ∀ x ∈ B, HasFDerivAt g (back φ D x) x :=
  hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    (fun _ hx => (pull_closed (hd _ hx) (hp _ hx)).1.differentiableWithinAt)
    (fun _ hx => (pull_closed (hd _ hx) (hp _ hx)).2)

lemma path_derivative {σ : ℝ → X} {g : X → ℝ} {s : ℝ}
    (hg : HasFDerivAt g (back φ D (σ s)) (σ s))
    (hp : DifferentiableAt ℝ φ (σ s)) (hs : DifferentiableAt ℝ σ s) :
    HasDerivAt (g ∘ σ) (D (φ (σ s)) (deriv (φ ∘ σ) s)) s := by
  rw [(hp.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv]
  exact hg.comp_hasDerivAt s hs.hasDerivAt

end Hol
end Heat.Flows
