module

public import Heat.Flows.FieldOperator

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



abbrev Data (E : Type) := Fin 4 → E

def observe (Z : E →L[ℝ] E) (r : PolyRow) (p : Labels) : Data E →L[ℝ] E :=
  ∑ i, (applyAt Z (r i) p).comp (.proj i)

def matrixAt (Z : E →L[ℝ] E) (T : PolyMatrix) (p : Labels) : Data E →L[ℝ] Data E :=
  ∑ i, (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => E) i).comp (observe Z (T i) p)

lemma observe_apply (Z : E →L[ℝ] E) (r : PolyRow) (p : Labels) (w : Data E) :
    observe Z r p w = ∑ i, aeval Z (r i p) (w i) := by
  rw [observe,sum_apply]
  rfl

lemma matrix_apply (Z : E →L[ℝ] E) (T : PolyMatrix) (p : Labels) (w : Data E) (i : Fin 4) :
    matrixAt Z T p w i = observe Z (T i) p w := by
  rw [matrixAt,sum_apply,Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · exact Pi.single_eq_same _ _
  · intro j _ hj
    exact Pi.single_eq_of_ne hj.symm _
  simp

variable [CompleteSpace E]

lemma Entries.analytic (h : Entries p r a) (Z : E →L[ℝ] E) :
    AnalyticAt ℝ (observe Z r) p := by
  unfold observe
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (((h i).operator Z).1.contDiffAt.clm_comp contDiffAt_const).analyticAt

lemma Coeffs.analytic (h : Coeffs p T V) (Z : E →L[ℝ] E) :
    AnalyticAt ℝ (matrixAt Z T) p := by
  unfold matrixAt
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (contDiffAt_const.clm_comp ((h i).analytic Z).contDiffAt).analyticAt

end Field
end Spectral
end Heat.Flows
