module

public import Heat.Flows.FieldDifferentiate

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


lemma Entries.motion (h : Entries p r a) (Z : E →L[ℝ] E) (v : Labels) (T : PolyMatrix)
    (w : Data E) :
    fderiv ℝ (observe Z r) p v w + observe Z r p (matrixAt Z T p w) =
      observe Z (move v T r) p w := by
  rw [h.derivative,observe_apply,observe_apply]
  have prod (a b : E →L[ℝ] E) (x : E) : (a*b) x = a (b x) := rfl
  simp only [move,Pi.add_apply,Finset.sum_apply,Pi.mul_apply,map_add,map_sum,map_mul,
    add_apply,sum_apply,prod,matrix_apply,
    observe_apply,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => aeval Z (r i p) (aeval Z (T i j p) (w j)))]

omit [CompleteSpace E] in
lemma observe_sub (Z : E →L[ℝ] E) (r s : PolyRow) (p : Labels) (w : Data E) :
    observe Z (r-s) p w = observe Z r p w - observe Z s p w := by
  simp only [observe_apply,Pi.sub_apply,map_sub,sub_apply,
    Finset.sum_sub_distrib]

omit [CompleteSpace E] in
lemma observe_zero (Z : E →L[ℝ] E) (h : point r p = 0) (w : Data E) :
    observe Z r p w = 0 := by
  rw [observe_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi : r i p = 0 := congrFun h i
  simp [hi]

end Field
end Spectral
end Heat.Flows
