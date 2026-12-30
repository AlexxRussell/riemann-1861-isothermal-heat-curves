module

public import Heat.Helmholtz.InputsDerivative

@[expose] public section

/-! Solve for a distinguished derivative in a simple polynomial constraint. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type*} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {j : I}

lemma off_pivot (h : Carries t s)
    (hd : ∀ k, k ≠ j → Known (readAt p) t (d i (s k))) (q : Poly I) :
    Known (readAt p) t (d i (applyAt s q) - applyAt s (pderiv j q)*d i (s j)) := by
  induction q using MvPolynomial.induction_on with
  | C z =>
    rw [applyAt_C,int_zero,MvPolynomial.pderiv_C,map_zero,zero_mul,sub_zero]
    exact Known.zero
  | add f g hf hg =>
    convert hf.add hg using 1
    simp only [map_add,d_add]
    ring
  | mul_X f k hf =>
    have hk : Known (readAt p) t
        (d i (s k) - applyAt s (pderiv j (MvPolynomial.X k))*d i (s j)) := by
      by_cases ht : k = j
      · rw [ht,MvPolynomial.pderiv_X_self,map_one,one_mul,sub_self]
        exact Known.zero
      rw [MvPolynomial.pderiv_X_of_ne ht,map_zero,zero_mul,sub_zero]
      exact hd k ht
    convert (hf.mul (h k)).add ((keep_known h (Known.poly f)).mul hk) using 1
    simp only [MvPolynomial.pderiv_mul,map_add,map_mul,applyAt_X,d_mul]
    ring

lemma pivot (h : Carries t s)
    (hd : ∀ k, k ≠ j → Known (readAt p) t (d i (s k)))
    {q : Poly I} (hz : applyAt s q = 0) (hg : Good (readAt p) (applyAt s (pderiv j q))) :
    Known (readAt p) t (d i (s j)) := by
  apply (keep_known h (Known.poly _)).cancel hg
  have ht := (off_pivot h hd q).neg
  rwa [hz,d_zero,zero_sub,neg_neg] at ht

end Parametric

end Heat.Helmholtz.Rational
