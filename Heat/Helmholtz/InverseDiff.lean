module

public import Heat.Helmholtz.JetDetermine
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

/-! Directional differentiation on the complexified analytic germ ring and on polynomials with germ coefficients. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {p : Point}

abbrev Bin (p : Point) := Polynomial (GA p)

def cDiff (u : Point) : GA p →+ GA p where
  toFun z := ⟨diff u z.re, diff u z.im⟩
  map_zero' := by
    apply QuadraticAlgebra.ext <;> simp
  map_add' z w := by apply QuadraticAlgebra.ext <;> simp

def cd (u : Point) : Derivation ℤ (GA p) (GA p) :=
  Derivation.mk' (cDiff u).toIntLinearMap (by
    intro z w
    change cDiff u (z*w) = z * cDiff u w + w * cDiff u z
    apply QuadraticAlgebra.ext <;> simp [cDiff] <;> ring)

lemma cd_lift (u : Point) (a : germs p) : cd u (lift p a) = lift p (diff u a) := by
  have hz : diff u (0 : germs p) = 0 := by simp
  change cDiff u (lift p a) = _
  apply QuadraticAlgebra.ext <;> simp [cDiff,hz]

lemma cd_solid (u : Point) (a : ℂ) : cd u (solid p a) = 0 := by
  change cDiff u (solid p a) = _
  apply QuadraticAlgebra.ext <;> simp [cDiff,ScalarJet.solid]

def pd (u : Point) : Derivation ℤ (Bin p) (Bin p) :=
  PolynomialModule.equivPolynomialSelf.compDer (cd u).mapCoeffs

lemma pd_X (u : Point) : pd u (Polynomial.X : Bin p) = 0 := by simp [pd]
lemma pd_C (u : Point) (a : GA p) : pd u (C a) = C (cd u a) := by
  simp [pd,←monomial_zero_left]

lemma pd_solid (u : Point) (A : RingC) : pd u (A.map (solid p)) = 0 := by
  induction A using Polynomial.induction_on with
  | C c => rw [Polynomial.map_C,pd_C,cd_solid,map_zero]
  | add A B ih ij => rw [Polynomial.map_add,map_add,ih,ij,add_zero]
  | monomial x n ih =>
    rw [pow_succ,←mul_assoc,Polynomial.map_mul,Polynomial.map_X,Derivation.leibniz,ih,pd_X]
    simp

def qcoord (p : Point) (i : Fin 3) := (coord i).map (solid p)

def flow (p : Point) : Derivation ℤ (Bin p) (Bin p) :=
  ∑ i, qcoord p i • pd (axis i)

lemma flow_apply (A : Bin p) :
    flow p A = ∑ i, qcoord p i * pd (axis i) A := by
  simp [flow,Fin.sum_univ_three]

lemma flow_C (a : GA p) :
    flow p (C a) = ∑ i, C (cd (axis i) a) * qcoord p i := by
  simp only [flow_apply,pd_C,mul_comm (qcoord _ _)]

lemma flow_const (A : RingC) : flow p (A.map (solid p)) = 0 := by
  simp [flow_apply,pd_solid]

lemma flow_q (i : Fin 3) : flow p (qcoord p i) = 0 := flow_const _

lemma flow_mul (A B : Bin p) :
    flow p (A*B) = flow p A * B + A * flow p B := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm B]

end Heat.Helmholtz.Invertible
