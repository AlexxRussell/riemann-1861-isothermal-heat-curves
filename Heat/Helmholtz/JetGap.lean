module

public import Heat.Helmholtz.JetCoprime

@[expose] public section

/-! At order five the conjugate cubes need the quadratic equation as well. Dividing at the simple root recovers the missing moment. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {L : RingC →ₗ[ℂ] ℂ} {d : ℕ} {z : ℂ} {F : RingC}

lemma strip_degree {Q : RingC} (h : (axisFactor z * Q).natDegree ≤ d+1) : Q.natDegree ≤ d := by
  by_cases hz : Q = 0
  · simp [hz]
  rw [axisFactor,natDegree_mul (X_sub_C_ne_zero _) hz,natDegree_X_sub_C] at h
  omega

lemma strip_factor (he : F.eval z = 0) (hf : F.derivative.eval z ≠ 0)
    (hh : F.natDegree ≤ 4) : ∃ Q, F = axisFactor z * Q ∧ Q.eval z ≠ 0 ∧ Q.natDegree ≤ 3 := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr he
  refine ⟨Q,hQ,?_,strip_degree (z := z) (hQ ▸ hh)⟩
  rw [hQ,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul,eval_add,eval_mul,
    eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at hf
  exact hf

def shifted (L : RingC →ₗ[ℂ] ℂ) (z : ℂ) : RingC →ₗ[ℂ] ℂ where
  toFun W := L (axisFactor z * W)
  map_add' := by intro X Y; rw [mul_add,map_add]
  map_smul' := by intro c W; rw [mul_smul_comm,map_smul]; rfl

lemma strip_spans (hd : 8 ≤ d) (he : F.eval z = 0) (hf : F.derivative.eval z ≠ 0)
    (hh : F.natDegree ≤ 4) (h : Kills L (d+1) 6 ((axisFactor z)^6))
    (hg : Kills L (d+1) 4 F) (W : RingC) (hw : W.natDegree ≤ d) :
    L (axisFactor z * W) = 0 := by
  obtain ⟨Q,hQ,hv,hq⟩ := strip_factor he hf hh
  apply bezout (L := shifted L z) (by decide) (factor_degree z 5) hq hd
    (coprime_power 5 hv) _ _ W hw
  · intro T ht
    change L (axisFactor z * (T * axisFactor z ^ 5)) = 0
    rw [mul_left_comm,←pow_succ']
    exact h _ (by omega)
  intro T ht
  change L (axisFactor z * (T * Q)) = 0
  rw [mul_left_comm,←hQ]
  exact hg _ (by omega)

lemma simple_span (hd : 8 ≤ d) (he : F.eval z = 0) (hf : F.derivative.eval z ≠ 0)
    (hh : F.natDegree ≤ 4) (h : Kills L (d+1) 6 ((axisFactor z)^6))
    (k : Kills L (d+1) 6 ((opposite z)^6)) (hg : Kills L (d+1) 4 F)
    (T : RingC) (ht : T.natDegree ≤ d+1) : L T = 0 := by
  let c := T.eval z / (opposite z).eval z ^ 6
  have hc : (T-C c*(opposite z)^6).eval z = 0 := by
    rw [eval_sub,eval_mul,eval_C,eval_pow,div_mul_cancel₀ _ (pow_ne_zero _ (opposite_ne z)),sub_self]
  obtain ⟨W,hW⟩ := dvd_iff_isRoot.mpr hc
  have hw : W.natDegree ≤ d := by
    apply strip_degree (z := z)
    rw [axisFactor,←hW]
    have hk : (C c * (opposite z)^6).natDegree ≤ 6 :=
      natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact opposite_degree _ 6)
    exact (natDegree_sub_le _ _).trans (max_le ht (by omega))
  have hh' := strip_spans hd he hf hh h hg W hw
  rw [axisFactor,←hW,map_sub,k _ (by rw [natDegree_C]; omega),sub_zero] at hh'
  exact hh'

end Heat.Helmholtz.ScalarJet
