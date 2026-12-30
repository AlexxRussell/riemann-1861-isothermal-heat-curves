module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real BigOperators Finset

namespace FirstIntegral

/-- Recursive power-series coefficients of the solution to
`u_y = -α(x, y) u_x`, `u(x, 0) = x`, where `α(x, y) = ∑ d i j x^i y^j`. -/
def coeff (d : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 1, 0 => 1
  | _, 0 => 0
  | m, n + 1 =>
    -((n + 1 : ℝ)⁻¹) * ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
      d i j * (m - i + 1 : ℝ) * coeff d (m - i + 1) (n - j)

private lemma choose_pred_pred_le (a b : ℕ) :
    Nat.choose a b ≤ Nat.choose (a + 1) (b + 1) := by
  rw [Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

private lemma choose_sub_le_aux (m n i j : ℕ) (hi : i ≤ m) (hj : j ≤ n) :
    Nat.choose (m - i + n - j) (m - i) ≤ Nat.choose (m + n) m := by
  have h1 : ∀ k, Nat.choose (m - i + (n - k)) (m - i) ≤ Nat.choose (m - i + n) (m - i) :=
    fun k => Nat.choose_le_choose (m - i) (by omega)
  have hstep : ∀ s, Nat.choose (m - i + n) (m - i) ≤
      Nat.choose (m - i + s + n) (m - i + s) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      refine ih.trans ?_
      rw [show m - i + (s + 1) + n = (m - i + s + n) + 1 by omega,
          show m - i + (s + 1) = (m - i + s) + 1 by omega]
      exact choose_pred_pred_le _ _
  have h3 := hstep i
  rw [show m - i + i = m by omega] at h3
  rw [show m - i + n - j = m - i + (n - j) by omega]
  exact (h1 j).trans h3

lemma mul_choose_eq (a b : ℕ) :
    (b + 1) * Nat.choose (a + 1) (b + 1) = (a + 1) * Nat.choose a b := by
  rw [mul_comm (b + 1)]
  exact (Nat.add_one_mul_choose_eq a b).symm

lemma sum_half_pow_le (m : ℕ) : ∑ i ∈ range (m + 1), (1 / 2 : ℝ) ^ i ≤ 2 := by
  have hgeom : (∑ i ∈ range (m + 1), (1 / 2 : ℝ) ^ i) * (1 - 1 / 2) = 1 - (1 / 2 : ℝ) ^ (m + 1) := by
    have := geom_sum_mul_neg (1 / 2 : ℝ) (m + 1)
    linarith
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
  linarith

/-- Elementary Cauchy-Kovalevskaya majorant bound:
`|coeff d m n| ≤ C^n * choose (m + n) m` with `C = max 1 (4 * M)`. -/
theorem coeff_bound {d : ℕ → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ i j, |d i j| ≤ M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) :
    ∀ n m, |coeff d m n| ≤ (max 1 (4 * M)) ^ n * (Nat.choose (m + n) m : ℝ) := by
  set C : ℝ := max 1 (4 * M)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC4 : 4 * M ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m
    cases n with
    | zero =>
      cases m with
      | zero => simp [coeff]
      | succ m =>
        cases m with
        | zero => simp [coeff]
        | succ m => simp [coeff]
    | succ n =>
      rw [coeff,abs_mul,abs_neg,abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1))]
      have hterm (i) (hi : i ∈ range (m + 1)) (j) (hj : j ∈ range (n + 1)) :
          |d i j * (m - i + 1 : ℝ) * coeff d (m - i + 1) (n - j)| ≤
            M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j *
              (C ^ n * ((m + n + 1 : ℝ) * (Nat.choose (m + n) m : ℝ))) := by
        have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hpos_m : (0 : ℝ) ≤ ((m : ℝ) - i + 1) := by
          have : (i : ℝ) ≤ m := Nat.cast_le.mpr him; linarith
        rw [abs_mul,abs_mul,abs_of_nonneg hpos_m]
        have hih := ih (n - j) (by omega) (m - i + 1)
        have hC_le : C ^ (n - j) ≤ C ^ n := pow_le_pow_right₀ hC1 (Nat.sub_le n j)
        have hch_eq : ((m - i + 1 : ℕ) : ℝ) * (Nat.choose (m - i + 1 + (n - j)) (m - i + 1) : ℝ) =
            ((m - i + (n - j) + 1 : ℕ) : ℝ) * (Nat.choose (m - i + (n - j)) (m - i) : ℝ) := by
          have h := mul_choose_eq (m - i + (n - j)) (m - i)
          rw [show m - i + (n - j) + 1 = m - i + 1 + (n - j) by omega] at h
          have h' : (m - i + 1) * Nat.choose (m - i + 1 + (n - j)) (m - i + 1) =
              (m - i + (n - j) + 1) * Nat.choose (m - i + (n - j)) (m - i) := by
            simpa only [show m - i + 1 + (n - j) = m - i + (n - j) + 1 by omega] using
              mul_choose_eq (m - i + (n - j)) (m - i)
          exact_mod_cast h'
        have hch_cast : (m - i + 1 : ℝ) = ((m - i + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add,Nat.cast_sub him,Nat.cast_one]
        have hch_le : (Nat.choose (m - i + (n - j)) (m - i) : ℝ) ≤ (Nat.choose (m + n) m : ℝ) := by
          have h := choose_sub_le_aux m n i j him hjn
          rw [show m - i + n - j = m - i + (n - j) by omega] at h
          exact_mod_cast h
        have hmn_le : ((m - i + (n - j) + 1 : ℕ) : ℝ) ≤ (m + n + 1 : ℝ) := by
          exact_mod_cast (by omega : m - i + (n - j) + 1 ≤ m + n + 1)
        calc |d i j| * (m - i + 1 : ℝ) * |coeff d (m - i + 1) (n - j)|
            ≤ (M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) * (m - i + 1 : ℝ) *
                (C ^ (n - j) * (Nat.choose (m - i + 1 + (n - j)) (m - i + 1) : ℝ)) := by
              gcongr
              exact hd i j
          _ ≤ (M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) * (m - i + 1 : ℝ) *
                (C ^ n * (Nat.choose (m - i + 1 + (n - j)) (m - i + 1) : ℝ)) := by
              gcongr
          _ = M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j * C ^ n *
                (((m - i + 1 : ℕ) : ℝ) * (Nat.choose (m - i + 1 + (n - j)) (m - i + 1) : ℝ)) := by
              rw [hch_cast]; ring
          _ = M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j * C ^ n *
                (((m - i + (n - j) + 1 : ℕ) : ℝ) * (Nat.choose (m - i + (n - j)) (m - i) : ℝ)) := by
              rw [hch_eq]
          _ ≤ M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j * C ^ n *
                ((m + n + 1 : ℝ) * (Nat.choose (m + n) m : ℝ)) := by
              gcongr
          _ = M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j *
                (C ^ n * ((m + n + 1 : ℝ) * (Nat.choose (m + n) m : ℝ))) := by ring
      have hsum : |∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
          d i j * (m - i + 1 : ℝ) * coeff d (m - i + 1) (n - j)| ≤
            4 * M * C ^ n * ((m + n + 1 : ℝ) * (Nat.choose (m + n) m : ℝ)) := by
        calc |∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
                d i j * (m - i + 1 : ℝ) * coeff d (m - i + 1) (n - j)|
            ≤ ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
                |d i j * (m - i + 1 : ℝ) * coeff d (m - i + 1) (n - j)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              gcongr with i hi
              exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
                M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j *
                  (C ^ n * ((m + n + 1 : ℝ) * (Nat.choose (m + n) m : ℝ))) := by
              gcongr with i hi j hj
              exact hterm i hi j hj
          _ = (∑ i ∈ range (m + 1), (1 / 2 : ℝ) ^ i) *
              (∑ j ∈ range (n + 1), (1 / 2 : ℝ) ^ j) *
              (M * C ^ n * ((m + n + 1 : ℝ) * (Nat.choose (m + n) m : ℝ))) := by
              rw [Finset.sum_mul,Finset.sum_mul]
              congr 1; ext i; rw [Finset.mul_sum,Finset.sum_mul]
              congr 1; ext j; ring
          _ ≤ 2 * 2 * (M * C ^ n * ((m + n + 1 : ℝ) * (Nat.choose (m + n) m : ℝ))) := by
              gcongr
              · exact sum_half_pow_le m
              · exact sum_half_pow_le n
          _ = 4 * M * C ^ n * ((m + n + 1 : ℝ) * (Nat.choose (m + n) m : ℝ)) := by ring
      have hpascal : (n + 1 : ℝ)⁻¹ * ((m + n + 1 : ℝ) * (Nat.choose (m + n) m : ℝ)) =
          (Nat.choose (m + (n + 1)) m : ℝ) := by
        have hnat : (n + 1) * Nat.choose (m + (n + 1)) m = (m + n + 1) * Nat.choose (m + n) m := by
          have h := Nat.add_one_mul_choose_eq (m + n) n
          have hs1 : Nat.choose (m + (n + 1)) m = Nat.choose (m + n + 1) (n + 1) := by
            rw [show m + (n + 1) = m + n + 1 by omega,
                ← Nat.choose_symm (show m ≤ m + n + 1 by omega),
                show m + n + 1 - m = n + 1 by omega]
          have hs2 : Nat.choose (m + n) m = Nat.choose (m + n) n := by
            rw [← Nat.choose_symm (show m ≤ m + n by omega),show m + n - m = n by omega]
          rw [hs1,hs2]
          linarith
        have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
        have hnatR : (n + 1 : ℝ) * (Nat.choose (m + (n + 1)) m : ℝ) =
            (m + n + 1 : ℝ) * (Nat.choose (m + n) m : ℝ) := by exact_mod_cast hnat
        field_simp
        linarith
      calc (n + 1 : ℝ)⁻¹ * |∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
              d i j * (m - i + 1 : ℝ) * coeff d (m - i + 1) (n - j)|
          ≤ (n + 1 : ℝ)⁻¹ * (4 * M * C ^ n * ((m + n + 1 : ℝ) * (Nat.choose (m + n) m : ℝ))) := by
            gcongr
        _ = (4 * M) * C ^ n * ((n + 1 : ℝ)⁻¹ * ((m + n + 1 : ℝ) * (Nat.choose (m + n) m : ℝ))) := by
            ring
        _ = (4 * M) * C ^ n * (Nat.choose (m + (n + 1)) m : ℝ) := by rw [hpascal]
        _ ≤ C * C ^ n * (Nat.choose (m + (n + 1)) m : ℝ) := by gcongr
        _ = C ^ (n + 1) * (Nat.choose (m + (n + 1)) m : ℝ) := by rw [pow_succ']

lemma coeff_geom_bound {d : ℕ → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ i j, |d i j| ≤ M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) (m n : ℕ) :
    |coeff d m n| ≤ (2 : ℝ) ^ m * (2 * max 1 (4 * M)) ^ n := by
  have hb := coeff_bound hM hd n m
  have hch : (Nat.choose (m + n) m : ℝ) ≤ (2 : ℝ) ^ (m + n) := by
    have : Nat.choose (m + n) m ≤ 2 ^ (m + n) :=
      (Finset.single_le_sum (f := fun k => Nat.choose (m + n) k) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose (m + n))
    exact_mod_cast this
  calc |coeff d m n|
      ≤ (max 1 (4 * M)) ^ n * (Nat.choose (m + n) m : ℝ) := hb
    _ ≤ (max 1 (4 * M)) ^ n * (2 : ℝ) ^ (m + n) := by gcongr
    _ = (2 : ℝ) ^ m * (2 * max 1 (4 * M)) ^ n := by rw [pow_add,mul_pow]; ring

end FirstIntegral
end Heat.Flows
