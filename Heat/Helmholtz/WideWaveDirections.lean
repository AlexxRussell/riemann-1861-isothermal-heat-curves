module

public import Heat.Helmholtz.WideWaveModulo

@[expose] public section

/-! Eleven integer tilts suffice after removing the repeated vertical factor of the determinant. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}

open Conic (coord coord_degree)
open Complex (I)

def tilt (r : ℝ) := coord 0 + C (r:ℂ) * coord 1

lemma tilt_degree (r : ℝ) : (tilt r).natDegree = 2 := by
  apply le_antisymm
  · exact natDegree_add_le_of_degree_le (coord_degree _) ((deg_mul
      (show (C (r:ℂ)).natDegree ≤ 0 by simp) (coord_degree 1)).trans (by decide))
  apply le_natDegree_of_ne_zero
  change (coord 0 + C (r:ℂ) * coord 1).coeff 2 ≠ 0
  rw [coeff_add,coeff_C_mul]
  change (C (1/2:ℂ) * (1-X^2)).coeff 2 +
    (r:ℂ) * (C (I/2) * (1+X^2)).coeff 2 ≠ 0
  simp only [coeff_C_mul,coeff_add,coeff_sub,coeff_X_pow,coeff_one]
  intro he
  have hr := congrArg Complex.re he
  norm_num [Complex.mul_re] at hr

lemma tilt_unique {z : ℂ} {r t : ℝ} (hr : (tilt r).eval z = 0)
    (ht : (tilt t).eval z = 0) : r = t := by
  rw [tilt,eval_add,eval_mul,eval_C] at hr ht
  have hz : (coord 1).eval z ≠ 0 := by
    intro h
    rw [h,mul_zero,add_zero] at hr
    change (C (1/2:ℂ)*(1-X^2)).eval z = 0 at hr
    change (C (I/2)*(1+X^2)).eval z = 0 at h
    simp only [eval_mul,eval_C,eval_sub,eval_one,eval_pow,eval_X,eval_add] at hr h
    have hc := (mul_eq_zero.mp h).resolve_left (by simp)
    have hh := (mul_eq_zero.mp hr).resolve_left (by norm_num)
    have h2 : (2:ℂ) = 0 := by linear_combination hh+hc
    norm_num at h2
  exact Complex.ofReal_injective (mul_right_cancel₀ hz (add_left_cancel (hr.trans ht.symm)))

lemma exists_tilt (hn : P ≠ 0) (hd : P.natDegree ≤ 10) :
    ∃ j : Fin 11, IsCoprime P (tilt j.val) := by
  classical
  by_contra! h
  have hx (j : Fin 11) : ∃ z : ℂ, P.eval z = 0 ∧ (tilt j.val).eval z = 0 := by
    by_contra! he
    apply h j
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    by_cases hz : P.eval z = 0
    · right
      simpa using he z hz
    left
    simpa using hz
  choose z hz hy using hx
  have hi : Function.Injective z := by
    intro i j hij
    have hq := tilt_unique (hy i) (hij.symm ▸ hy j)
    exact Fin.ext (by exact_mod_cast hq)
  have hs : Finset.univ.image z ⊆ P.roots.toFinset := by
    rintro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (hz i))
  have hh := (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans hd))
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at hh
  contradiction

lemma good_tilt {R : Rows} (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 6)
    (he : det R = P^6*Q) (hn : det R ≠ 0) :
    ∃ j : Fin 11, IsCoprime (det R) (tilt j.val) := by
  rw [he] at hn ⊢
  have hh := mul_ne_zero_iff.mp hn
  obtain ⟨j,hj⟩ := exists_tilt (mul_ne_zero (show P ≠ 0 by intro h; simp [h] at hh) hh.2)
    ((deg_mul hp hq).trans (by decide))
  exact ⟨j,((hj.of_mul_left_left).pow_left).mul_left hj.of_mul_left_right⟩

end WideWave

end Heat.Helmholtz.Rational
