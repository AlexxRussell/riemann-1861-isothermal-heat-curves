module

public import Heat.Helmholtz.InverseColumn

@[expose] public section

/-! A nonzero real cubic restricted to the null conic has no projective root of multiplicity four. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


open ScalarJet (axisFactor opposite antipode Reflected antipodal factor_degree coprime_power opposite_ne)

variable {p : Point} {A : RingC} {z : ℂ} {s t : Option ℂ} {c : ℂ}

lemma reflect_J (h : Reflected s t c) (k : ℕ) (a : germs p) :
    J (direction t) k a = c^k * star (J (direction s) k a) := by
  induction k generalizing a with
  | zero => simp [J,ev]
  | succ k ih =>
    rw [J,J,star_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [star_mul,ih,h i,pow_succ]
    ring

lemma reflect_wr (h : Reflected s t c) (m l : germs p) :
    wr (direction t) m l = c^3 * star (wr (direction s) m l) := by
  simp only [wr,reflect_J h,star_sub,star_mul]
  ring

def SymmetricSix (A : RingC) :=
  ∀ x : ℂ, x ≠ 0 → A.eval x = -x^6 * star (A.eval (antipode x))

lemma symmetric_six (m l : germs p) : SymmetricSix ((bend m l).map (read p)) := by
  intro x hx
  have ht (y : ℂ) := bend_at (some y) m l
  simp only [finite_spot] at ht
  rw [ht,ht,reflect_wr (antipodal hx)]
  simp only [star_mul,star_pow,star_div₀,star_neg,star_one,star_star]
  field_simp

lemma mirror_six (h : SymmetricSix A) {a b d : ℂ}
    (hf : A = (axisFactor z)^4 * (C a + C b * Polynomial.X + C d * Polynomial.X^2)) :
    A = (opposite z)^4 * (-C (star d) + C (star b) * Polynomial.X -
      C (star a) * Polynomial.X^2) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono
  intro x hx
  have hn : x ≠ 0 := hx.2
  change A.eval x = _
  rw [h _ hn,hf]
  simp only [axisFactor,opposite,antipode,eval_mul,eval_pow,eval_sub,eval_add,eval_neg,
    eval_X,eval_C,eval_one,star_div₀,star_mul,star_sub,star_add,star_pow,star_neg,star_one,star_star]
  field_simp
  ring

lemma symmetric_not_four (h : SymmetricSix A) (hn : A ≠ 0) (hd : A.natDegree ≤ 6)
    (z : ℂ) : ¬ (axisFactor z)^4 ∣ A := by
  intro he
  have hdv := he
  obtain ⟨Q,hQ⟩ := he
  have hq : Q ≠ 0 := fun he => hn (by rw [hQ,he,mul_zero])
  have hf : axisFactor z ≠ 0 := X_sub_C_ne_zero z
  rw [hQ,natDegree_mul (pow_ne_zero _ hf) hq,factor_degree] at hd
  have hb := Q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one] at hb
  rw [hb] at hQ
  have hh := mirror_six h hQ
  rw [hh] at hdv
  have hc := coprime_power (z := z) 4 (F := opposite z ^ 4)
    (by rw [eval_pow]; exact pow_ne_zero _ (opposite_ne z))
  have hz := right_ne_zero_of_mul (hh ▸ hn : (opposite z)^4 *
    (-C (star (Q.coeff 2)) + C (star (Q.coeff 1)) * Polynomial.X -
      C (star (Q.coeff 0)) * Polynomial.X^2) ≠ 0)
  have ht := natDegree_le_of_dvd (hc.dvd_of_dvd_mul_left hdv) hz
  rw [factor_degree] at ht
  have hl (a b d : ℂ) : (-C d + C b * Polynomial.X - C a * Polynomial.X^2).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp))))
      (natDegree_mul_le.trans (by simp)))
  exact (show ¬ (4:ℕ) ≤ 2 by decide) (ht.trans (hl _ _ _))

theorem no_chain {m l : germs p} {w : GA p} (hn : (bend m l).map (read p) ≠ 0)
    (ht : Transverse w) (hh : ∀ k ≤ 3, ((flow p)^[k] (bend m l)).eval w = 0) : False :=
  symmetric_not_four (symmetric_six _ _) hn (bend_degree _ _) _ (order_read ht hh)

end Heat.Helmholtz.Invertible
