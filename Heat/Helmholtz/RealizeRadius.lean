module

public import Heat.Helmholtz.RealizeSeries

@[expose] public section

/-! Exponential norm bounds give a positive convergence radius for each ring element. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

variable {A I : Type*} [CommRing A] {s : I → A} {a b : A}

variable {E : Space A}

open scoped NNReal ENNReal

lemma series_bound (hC : 0 ≤ C) (hB : 0 ≤ B) (h : Bounded E n C B a) :
    ‖series E a n‖ ≤ C * (3*B)^n := by
  have hu (u : Word n) : ‖coefficient E a u‖ ≤ C*B^n := by
    have ht := h (List.ofFn u) (le_of_eq List.length_ofFn)
    rw [List.length_ofFn] at ht
    rw [coefficient,norm_div,Real.norm_natCast,div_le_iff₀ (by positivity)]
    exact ht.trans (mul_le_mul_of_nonneg_left (weight_le _) (by positivity))
  calc
    _ ≤ ∑ _u : Word n, C*B^n := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun u _ => ?_
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (monomial_bound u)).trans (hu u)
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Word,Fintype.card_fun,Fintype.card_fin,
        Nat.cast_pow,Nat.cast_ofNat,mul_pow]
      ring

theorem Generates.radius [Fintype I] (hg : Generates s) (E : Space A) (a : A) :
    0 < (series E a).radius := by
  obtain ⟨M,B,hM,hB,hg'⟩ := hg.uniform E
  obtain ⟨C,hC,hV⟩ := hg.bound E (zero_le_one.trans hM) a
  have hB' : 0 < 3*B := by linarith
  let r : ℝ≥0 := ⟨(3*B)⁻¹,(inv_pos.mpr hB').le⟩
  have hr : 0 < r := inv_pos.mpr hB'
  apply (ENNReal.coe_pos.mpr hr).trans_le
  apply (series E a).le_radius_of_bound C
  intro n
  have h := series_bound hC (zero_le_one.trans hB) (hV n B (zero_le_one.trans hB) (hg' n))
  apply (mul_le_mul_of_nonneg_right h (show 0 ≤ (r:ℝ)^n by positivity)).trans
  change C * (3 * B)^n * ((3 * B)⁻¹)^n ≤ C
  rw [mul_assoc,←mul_pow,mul_inv_cancel₀ hB'.ne',one_pow,mul_one]

end Realize

end Heat.Helmholtz.Rational
