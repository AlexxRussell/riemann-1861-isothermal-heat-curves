module

public import Heat.Helmholtz.JetReflect

@[expose] public section

/-! An antipodal real quartic cannot have a triple root. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {p : Point} {A : RingC} {z : ℂ}

def SymmetricFour (A : RingC) := ∀ x : ℂ, x ≠ 0 → A.eval x = x^4 * star (A.eval (antipode x))

lemma symmetric_four (η : ℝ) (C : Fin 3 → germs p) : SymmetricFour (P η C) := by
  intro x hx
  have hh := (antipodal hx).P η C
  rw [finite_spot,finite_spot] at hh
  rw [hh]
  simp only [star_mul,star_pow,star_div₀,star_neg,star_one,star_star]
  field_simp

lemma mirror_factor (h : SymmetricFour A) {a b : ℂ}
    (hf : A = (axisFactor z)^3 * (C a * Polynomial.X + C b)) :
    A = (opposite z)^3 * (C (star a) - C (star b) * Polynomial.X) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono
  intro x hx
  have hn : x ≠ 0 := hx.2
  change A.eval x = _
  rw [h _ hn,hf]
  simp only [axisFactor,opposite,antipode,eval_mul,eval_pow,eval_sub,eval_add,eval_X,eval_C,
    eval_one,star_div₀,star_mul,star_sub,star_add,star_pow,star_neg,star_one,star_star]
  field_simp
  ring

lemma symmetric_not_triple (h : SymmetricFour A) (hn : A ≠ 0) (hd : A.natDegree ≤ 4)
    (z : ℂ) : ¬ (axisFactor z)^3 ∣ A := by
  intro he
  have hdv := he
  obtain ⟨Q,hQ⟩ := he
  have hq : Q ≠ 0 := fun he => hn (by rw [hQ,he,mul_zero])
  have hf : axisFactor z ≠ 0 := X_sub_C_ne_zero z
  rw [hQ,natDegree_mul (pow_ne_zero _ hf) hq,factor_degree] at hd
  obtain ⟨a,b,hb⟩ := exists_eq_X_add_C_of_natDegree_le_one (show Q.natDegree ≤ 1 by omega)
  rw [hb] at hQ
  have hh := mirror_factor h hQ
  rw [hh] at hdv
  have hc := coprime_power (z := z) 3 (F := opposite z ^ 3)
    (by rw [eval_pow]; exact pow_ne_zero _ (opposite_ne z))
  have hz : C (star a) - C (star b) * Polynomial.X ≠ 0 :=
    fun hz => hn (by rw [hh,hz,mul_zero])
  have ht := natDegree_le_of_dvd (hc.dvd_of_dvd_mul_left hdv) hz
  rw [factor_degree] at ht
  have hl : (C (star a) - C (star b) * Polynomial.X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  omega

lemma triple_factor (ha : A.eval z = 0) (hb : A.derivative.eval z = 0)
    (hc : A.derivative.derivative.eval z = 0) : (axisFactor z)^3 ∣ A := by
  obtain ⟨B,hB⟩ := dvd_iff_isRoot.mpr ha
  have he : A.derivative = B + (Polynomial.X - C z) * B.derivative := by
    rw [hB,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul]
  rw [he,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at hb
  rw [he,map_add,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul,
    eval_add,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at hc
  have hh : B.derivative.eval z = 0 := by linear_combination hc/2
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hb
  rw [hQ,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul,eval_add,eval_mul,
    eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at hh
  obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr hh
  refine ⟨T,?_⟩
  rw [hB,hQ,hT,axisFactor]
  ring

end Heat.Helmholtz.ScalarJet
