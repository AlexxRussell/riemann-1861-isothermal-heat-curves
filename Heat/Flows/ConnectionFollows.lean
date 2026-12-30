module

public import Heat.Flows.ConnectionEquations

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


namespace Connection

open Reduced
variable {M N : Law} {n : ℕ} {Z : FiniteHeat.Coeff n →L[ℝ] FiniteHeat.Coeff n}
    {f : Labels → Data (FiniteHeat.Coeff n)}


def component (f : Labels → Data (FiniteHeat.Coeff n)) (i : Fin 4) (j : Fin n) :=
  fun p => f p i j

def Follows (M N : Law) (Z : FiniteHeat.Coeff n →L[ℝ] FiniteHeat.Coeff n)
    (f : Labels → Data (FiniteHeat.Coeff n)) (p : Labels) :=
  Frobenius.Parallel (matrixAt Z (hor M N)) (matrixAt Z (ver M N)) p f

lemma Follows.smooth (h : Follows M N Z f p) (i : Fin 4) (j : Fin n) (k : ℕ) :
    ContDiffAt ℝ k (component f i j) p :=
  contDiffAt_pi.mp (contDiffAt_pi.mp (h.1 k) i) j

lemma step_component (h : DifferentiableAt ℝ f p) (v : Labels) (i : Fin 4) (j : Fin n) :
    step v (component f i j) p = fderiv ℝ f p v i j := by
  have hi := differentiableAt_pi.mp h i
  unfold component step
  rw [fderiv_apply hi]
  change fderiv ℝ (fun y => f y i) p v j = _
  rw [fderiv_apply h]
  rfl

lemma Follows.left (h : Follows M N Z f p) (i : Fin 4) (j : Fin n) :
    step e₁ (component f i j) p = test Z p (f p) (hor M N i) j := by
  rw [step_component ((h.1 1).differentiableAt (by simp)),h.2.1,matrix_apply]
  rfl

lemma Follows.right (h : Follows M N Z f p) (i : Fin 4) (j : Fin n) :
    step e₂ (component f i j) p = test Z p (f p) (ver M N i) j := by
  rw [step_component ((h.1 1).differentiableAt (by simp)),h.2.2,matrix_apply]
  rfl

lemma Follows.first (h : Follows M N Z f p) (j : Fin n) :
    step e₁ (component f 0 j) p = component f 1 j p := (h.left 0 j).trans
      (congrFun (test_unit Z (f p) 1 p) j)

lemma Follows.second (h : Follows M N Z f p) (j : Fin n) :
    step e₂ (component f 0 j) p = component f 2 j p := (h.right 0 j).trans
      (congrFun (test_unit Z (f p) 2 p) j)


end Connection
end Field
end Spectral
end Heat.Flows
