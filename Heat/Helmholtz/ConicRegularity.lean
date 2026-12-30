module

public import Heat.Helmholtz.ConicMatrix

@[expose] public section

/-! Analyticity of polynomial coefficients of the contracted differential rows. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {p : Point} {P Q : Point → RingC} {f : Scalar}

def AnalyticCoeffs (P : Point → RingC) (p : Point) :=
  ∀ i, AnalyticAt ℝ (fun x => (P x).coeff i) p

lemma coeffs_const (P : RingC) (p : Point) :
    AnalyticCoeffs (fun _ => P) p := fun _ => analyticAt_const

lemma AnalyticCoeffs.add (h : AnalyticCoeffs P p) (g : AnalyticCoeffs Q p) :
    AnalyticCoeffs (fun x => P x + Q x) p := by
  intro i
  simp only [coeff_add]
  exact (h i).add (g i)

lemma AnalyticCoeffs.mul (h : AnalyticCoeffs P p) (g : AnalyticCoeffs Q p) :
    AnalyticCoeffs (fun x => P x * Q x) p := by
  intro i
  simp only [coeff_mul]
  exact Finset.analyticAt_fun_sum _ fun j _ => (h j.1).mul (g j.2)

lemma coeffs_sum {I : Type*} [Fintype I] (P : I → Point → RingC)
    (h : ∀ i, AnalyticCoeffs (P i) p) :
    AnalyticCoeffs (fun x => ∑ i, P i x) p := by
  intro i
  simp only [finsetSum_coeff]
  exact Finset.analyticAt_fun_sum _ fun j _ => h j i

lemma coeffs_ofReal (hf : AnalyticAt ℝ f p) :
    AnalyticCoeffs (fun x => C (f x : ℂ)) p := by
  intro i
  by_cases hz : i = 0
  · subst i
    simp only [coeff_C_zero]
    exact (Complex.ofRealCLM.analyticAt _).comp hf
  simp only [coeff_C,hz,ite_false]
  exact analyticAt_const

def axisPower : ℕ → Scalar → Point → RingC
  | 0, f, x => C (f x : ℂ)
  | k+1, f, x => ∑ i, axisPower k (D (axis i) f) x * coord i

lemma axisPower_analytic (k : ℕ) (hf : AnalyticAt ℝ f p) :
    AnalyticCoeffs (axisPower k f) p := by
  induction k generalizing f with
  | zero =>
    simp only [AnalyticCoeffs,axisPower]
    exact coeffs_ofReal hf
  | succ k ih =>
    simp only [AnalyticCoeffs,axisPower]
    exact coeffs_sum (fun i x => axisPower k (D (axis i) f) x * coord i)
      (fun i => (ih (anaD hf _)).mul (coeffs_const _ _))

lemma axisPower_bump {ι : Type*} (k : ℕ) (A : ι → germs p) (i : ι)
    (hf : AnalyticAt ℝ f p) (he : A i = Null.atPoint hf) :
    bump k A i = axisPower k f p := by
  induction k generalizing ι f with
  | zero => rw [bump,axisPower,he,ev,evaluate_at]
  | succ k ih =>
    rw [bump,lowerRow,axisPower]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih _ _ (anaD hf (axis j)) (by rw [Line.expand,he,value])]

end Heat.Helmholtz.Conic
