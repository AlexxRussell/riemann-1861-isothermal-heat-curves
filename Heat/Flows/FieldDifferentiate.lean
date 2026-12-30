module

public import Heat.Flows.FieldAction

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}

open Reduced.Flat
variable {r s : PolyRow} {a b : GermRow p} {T : PolyMatrix} {V : GermTable p}


variable {S : PolyMatrix} {W : GermTable p}


open scoped ContDiff
open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E →L[ℝ] E}



variable [CompleteSpace E]


lemma at_const {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Labels → X →L[ℝ] Y}
    (h : AnalyticAt ℝ F p) (w : X) (v : Labels) :
    fderiv ℝ (fun t => F t w) p v = fderiv ℝ F p v w := by
  rw [fderiv_clm_apply h.differentiableAt (differentiableAt_const _)]
  simp

lemma Entries.derivative (h : Entries p r a) (Z : E →L[ℝ] E) (w : Data E) (v : Labels) :
    fderiv ℝ (observe Z r) p v w = ∑ i, aeval Z (dir v (r i) p) (w i) := by
  rw [← at_const (h.analytic Z)]
  have he : (fun t => observe Z r t w) = fun t => ∑ i, applyAt Z (r i) t (w i) :=
    funext fun t => observe_apply _ _ _ _
  rw [he,fderiv_fun_sum, sum_apply]
  · apply Finset.sum_congr rfl
    intro i _
    rw [at_const ((h i).operator Z).1,((h i).operator Z).2,(h i).mark_dir]
  intro i _
  exact ((h i).operator Z).1.differentiableAt.clm_apply (differentiableAt_const _)

lemma Coeffs.derivative (h : Coeffs p T V) (Z : E →L[ℝ] E) (w : Data E) (v : Labels)
    (i : Fin 4) :
    fderiv ℝ (matrixAt Z T) p v w i = fderiv ℝ (observe Z (T i)) p v w := by
  rw [← at_const (h.analytic Z),← at_const ((h i).analytic Z)]
  have he : (fun t => observe Z (T i) t w) = fun t => matrixAt Z T t w i :=
    funext fun t => (matrix_apply _ _ _ _ _).symm
  have hd := (h.analytic Z).differentiableAt.clm_apply (differentiableAt_const w)
  rw [he,fderiv_apply hd]
  rfl

end Field
end Spectral
end Heat.Flows
