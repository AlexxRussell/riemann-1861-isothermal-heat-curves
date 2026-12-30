module

public import Heat.Helmholtz.EikonalZero
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

@[expose] public section

/-! Coordinate symmetry and the real Poincaré lemma in the three spatial coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Umbilic (Vec)
open Line (pack)

variable {p : Point} {f : Scalar} {A : Point → Point} {U : Vec p}

def covector : Point →L[ℝ] (Point →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (dotProductEquiv ℝ (Fin 3) v).toContinuousLinearMap
      map_add' := by intro a b; rw [map_add,map_add]
      map_smul' := by intro c a; rw [map_smul,map_smul]; rfl }

lemma covector_apply (x y : Point) : covector x y = x ⬝ᵥ y := rfl

def symmetric (A : Point → Point) (p : Point) :=
  ∀ i j, D (axis i) A p j = D (axis j) A p i

def traceless (A : Point → Point) (p : Point) :=
  D (axis 0) A p 0 + D (axis 1) A p 1 + D (axis 2) A p 2 = 0

lemma directional (ha : AnalyticAt ℝ A p) (u : Point) (i : Fin 3) :
    D u A p i = (fun j => D (axis j) A p i) ⬝ᵥ u := by
  rw [← D_coord _ ha,D_grad _ (anaCoord ha i)]
  congr 1
  funext j
  exact ((partial_at (anaCoord ha i).differentiableAt j).deriv).trans
    (D_coord (axis j) ha i)

lemma symmetric.full (h : symmetric A p) (ha : AnalyticAt ℝ A p) (u v : Point) :
    D u A p ⬝ᵥ v = D v A p ⬝ᵥ u := by
  unfold dotProduct
  simp only [directional ha u,directional ha v,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h i j]
  ring

lemma symmetric.form (h : symmetric A p) (ha : AnalyticAt ℝ A p) (u v : Point) :
    fderiv ℝ (covector ∘ A) p u v = fderiv ℝ (covector ∘ A) p v u := by
  rw [fderiv_comp p covector.differentiableAt ha.differentiableAt,covector.fderiv]
  exact h.full ha u v

lemma analytic_form (ha : AnalyticAt ℝ A p) : AnalyticAt ℝ (covector ∘ A) p :=
  (covector.analyticAt _).comp ha

theorem potential {B : Set Point} (ho : IsOpen B) (hc : Convex ℝ B)
    (ha : AnalyticOnNhd ℝ A B) (hs : ∀ x ∈ B, symmetric A x) :
    ∃ f : Scalar, ∀ x ∈ B, HasFDerivAt f (covector (A x)) x :=
  hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    (show DifferentiableOn ℝ (covector ∘ A) B from
      fun x hx => (analytic_form (ha x hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hs x hx).form (ha x hx))

end Heat.Helmholtz.Elliptic
