module

public import Heat.Helmholtz.JetPowers

@[expose] public section

/-! Coprimality of the binary factors, and the double-root spanning calculation. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {L : RingC →ₗ[ℂ] ℂ} {d : ℕ} {z : ℂ} {F : RingC}

lemma factor_degree (z : ℂ) (m : ℕ) : ((axisFactor z)^m).natDegree = m := by
  rw [axisFactor,natDegree_pow,natDegree_X_sub_C,mul_one]

lemma opposite_degree (z : ℂ) (m : ℕ) : ((opposite z)^m).natDegree ≤ m := by
  rw [natDegree_pow]
  have ht : (opposite z).natDegree ≤ 1 := by
    rw [opposite]
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) (natDegree_mul_le.trans (by simp))
  exact (Nat.mul_le_mul_left m ht).trans (by simp)

lemma opposite_ne (z : ℂ) : (opposite z).eval z ≠ 0 := by
  rw [opposite,eval_add,eval_one,eval_mul,eval_C,eval_X,mul_comm,Complex.star_def,Complex.mul_conj]
  intro he
  have hh := congrArg Complex.re he
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at hh
  linarith [Complex.normSq_nonneg z]

lemma coprime_power (m : ℕ) (hf : F.eval z ≠ 0) : IsCoprime ((axisFactor z)^m) F := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro t
  by_cases he : t = z
  · right
    simpa [he]
  left
  simpa [axisFactor] using
    pow_ne_zero m (sub_ne_zero.mpr he)

lemma double_span (hd : 8 ≤ d) (h : Kills L d 4 ((axisFactor z)^4))
    (k : Kills L d 4 ((opposite z)^4)) (T : RingC) (ht : T.natDegree ≤ d) : L T = 0 :=
  bezout (by decide) (factor_degree z 4) (opposite_degree z 4) hd
    (coprime_power 4 (by rw [eval_pow]; exact pow_ne_zero _ (opposite_ne z))) h k T ht

end Heat.Helmholtz.ScalarJet
