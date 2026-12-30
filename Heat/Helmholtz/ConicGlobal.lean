module

public import Heat.Helmholtz.ConicRegularity

@[expose] public section

/-! Global analytic representatives of the polynomial rows on the null cone. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {B : Set Point} {a b c : Scalar} {p : Point} {μ ν σ : ℝ}

def exterior (a b c : Scalar) (i : Fin 3) : Point → Point :=
  ![Helmholtz.tangent b c,Helmholtz.tangent c a,Helmholtz.tangent a b] i

def tabulate (a b c : Scalar) (k : ℕ) (x : Point) : Row :=
  fun i => ∑ j, axisPower k (fun z => exterior a b c i z j) x * coord j

lemma exterior_analytic (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hc : AnalyticAt ℝ c p) (i : Fin 3) : AnalyticAt ℝ (exterior a b c i) p := by
  fin_cases i
  · exact anaTangent hb hc
  · exact anaTangent hc ha
  exact anaTangent ha hb

lemma tabulate_analytic (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hc : AnalyticAt ℝ c p) (k : ℕ) (i : Fin 3) :
    AnalyticCoeffs (fun x => tabulate a b c k x i) p :=
  coeffs_sum (fun j x => axisPower k (fun z => exterior a b c i z j) x * coord j)
    (fun j => (axisPower_analytic k (anaCoord (exterior_analytic ha hb hc i) j)).mul (coeffs_const _ _))

lemma exterior_cof (ho : IsOpen B) (hp : p ∈ B) (ht : Triple B a b c μ ν σ) (i : Fin 3) :
    cof (input ho hp ht) i = pack (exterior_analytic
      (Reg.eigen_analytic ho ht.first _ hp) (Reg.eigen_analytic ho ht.second _ hp)
      (Reg.eigen_analytic ho ht.third _ hp) i) := by
  fin_cases i <;> simp only [cof,input,Matrix.cons_val,grad_at,cross_pack] <;> rfl

lemma tabulate_roots (ho : IsOpen B) (hp : p ∈ B) (ht : Triple B a b c μ ν σ) (k : ℕ) :
    tabulate a b c k p = Conic.roots (input ho hp ht) k := by
  funext i
  rw [tabulate,Conic.roots,principal,lowerRow]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := exterior_analytic (Reg.eigen_analytic ho ht.first _ hp)
    (Reg.eigen_analytic ho ht.second _ hp) (Reg.eigen_analytic ho ht.third _ hp) i
  rw [axisPower_bump k _ _ (anaCoord he j) (by rw [adj,exterior_cof]; rfl)]

end Heat.Helmholtz.Conic
