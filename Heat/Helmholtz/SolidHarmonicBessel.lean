module

public import Heat.Helmholtz.SolidHarmonicPoly
public import Heat.Helmholtz.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Radial Bessel coefficients `B_l(μ r²)`, the exact polynomial Laplacian identity
`Δ(r^{2(j+1)} h_l) = 2(j+1)(2l + 2j + 3) r^{2j} h_l` for homogeneous harmonic `h_l`,
and uniqueness of the solid-harmonic coefficient sequence for any Helmholtz Taylor jet
`Δ p_n = μ p_{n-2}`. -/

noncomputable section
namespace Heat.Helmholtz.SolidHarmonic
open MvPolynomial BigOperators
open scoped Matrix

/-- Exact series coefficient of `B_l(μ r²) = ∑_j c l j μ * r^{2j}`, normalized by
`c l 0 μ = 1` and `2(j+1)(2l + 2(j+1) + 1) * c l (j+1) μ = μ * c l j μ`. -/
def coeffB (l : ℕ) (μ : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => coeffB l μ j * (μ / (2 * ((j + 1 : ℕ) : ℝ) * (2 * (l : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1)))

/-- The radial factor `B_l(μ t) = ∑' j, coeffB l μ j * t ^ j` (an entire function of `t`,
equal to `Γ(l + 3/2) * Re(₀F̃₁(; l + 3/2; μ t / 4))`). -/
def radialB (l : ℕ) (μ t : ℝ) : ℝ :=
  ∑' j : ℕ, coeffB l μ j * t ^ j

lemma coeffB_zero (l : ℕ) (μ : ℝ) : coeffB l μ 0 = 1 := rfl

lemma coeffB_step (l j : ℕ) (μ : ℝ) :
    2 * ((j + 1 : ℕ) : ℝ) * (2 * (l : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1) * coeffB l μ (j + 1) =
      μ * coeffB l μ j := by
  have hd : 2 * ((j + 1 : ℕ) : ℝ) * (2 * (l : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1) ≠ 0 := by
    positivity
  change 2 * ((j + 1 : ℕ) : ℝ) * (2 * (l : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1) *
    (coeffB l μ j * (μ / (2 * ((j + 1 : ℕ) : ℝ) * (2 * (l : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1)))) =
    μ * coeffB l μ j
  field_simp [hd]

lemma abs_coeffB_le (l j : ℕ) (μ : ℝ) :
    |coeffB l μ j| ≤ (|μ| / 4) ^ j / (j.factorial : ℝ) := by
  induction j with
  | zero => simp [coeffB]
  | succ j ih =>
    unfold coeffB
    rw [abs_mul, abs_div]
    have hden_pos : 0 < 2 * ((j + 1 : ℕ) : ℝ) * (2 * (l : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1) := by
      positivity
    rw [abs_of_pos hden_pos]
    have hfac : 4 * ((j + 1 : ℕ) : ℝ) ≤
        2 * ((j + 1 : ℕ) : ℝ) * (2 * (l : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1) := by
      have : (2 : ℝ) ≤ 2 * (l : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1 := by
        have hl : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
        have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        linarith
      have hpos : (0 : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have hstep : |μ| / (2 * ((j + 1 : ℕ) : ℝ) * (2 * (l : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1)) ≤
        (|μ| / 4) / ((j + 1 : ℕ) : ℝ) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (abs_nonneg μ) (by positivity) hfac
    calc
      |coeffB l μ j| * (|μ| / (2 * ((j + 1 : ℕ) : ℝ) * (2 * (l : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1)))
          ≤ ((|μ| / 4) ^ j / (j.factorial : ℝ)) * ((|μ| / 4) / ((j + 1 : ℕ) : ℝ)) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
      _ = (|μ| / 4) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ, pow_succ]
            push_cast
            have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
            have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hf, hj1]

lemma summable_radialB (l : ℕ) (μ t : ℝ) :
    Summable (fun j : ℕ => coeffB l μ j * t ^ j) := by
  refine Summable.of_norm_bounded (g := fun j : ℕ => (|μ| * |t| / 4) ^ j / (j.factorial : ℝ))
    (Real.summable_pow_div_factorial _) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |coeffB l μ j| * |t| ^ j
        ≤ ((|μ| / 4) ^ j / (j.factorial : ℝ)) * |t| ^ j :=
          mul_le_mul_of_nonneg_right (abs_coeffB_le l j μ) (pow_nonneg (abs_nonneg t) j)
    _ = (|μ| * |t| / 4) ^ j / (j.factorial : ℝ) := by
          rw [div_pow, div_pow, mul_pow]; ring

lemma hasSum_radialB (l : ℕ) (μ t : ℝ) :
    HasSum (fun j : ℕ => coeffB l μ j * t ^ j) (radialB l μ t) :=
  (summable_radialB l μ t).hasSum

lemma abs_radialB_le (l : ℕ) (μ t : ℝ) :
    |radialB l μ t| ≤ Real.exp (|μ| * |t| / 4) := by
  have he : HasSum (fun j : ℕ => (|μ| * |t| / 4) ^ j / (j.factorial : ℝ))
      (Real.exp (|μ| * |t| / 4)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial _).hasSum
  have hs := summable_radialB l μ t
  have hbound (j : ℕ) : ‖coeffB l μ j * t ^ j‖ ≤ (|μ| * |t| / 4) ^ j / (j.factorial : ℝ) := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |coeffB l μ j| * |t| ^ j
          ≤ ((|μ| / 4) ^ j / (j.factorial : ℝ)) * |t| ^ j :=
            mul_le_mul_of_nonneg_right (abs_coeffB_le l j μ) (pow_nonneg (abs_nonneg t) j)
      _ = (|μ| * |t| / 4) ^ j / (j.factorial : ℝ) := by
            rw [div_pow, div_pow, mul_pow]; ring
  have hsn : Summable (fun j : ℕ => ‖coeffB l μ j * t ^ j‖) := hs.norm
  exact (norm_tsum_le_tsum_norm hsn).trans (hasSum_le hbound hsn.hasSum he)

/-- Link between `coeffB l μ j` and `Complex.regularizedHGFunCoeff 0 {(l : ℂ) + 3/2} j`. -/
lemma coeffB_eq_hgCoeff (l j : ℕ) (μ : ℝ) :
    ((coeffB l μ j : ℝ) : ℂ) =
      ((Real.Gamma ((l : ℝ) + 3 / 2) : ℝ) : ℂ) *
        Complex.regularizedHGFunCoeff 0 {(l : ℂ) + 3 / 2} j *
        ((μ / 4 : ℝ) : ℂ) ^ j := by
  induction j with
  | zero =>
    have hpos : 0 < (l : ℝ) + 3 / 2 := by positivity
    have hgn : Complex.Gamma ((l : ℂ) + 3 / 2) ≠ 0 := by
      have : (((l : ℝ) + 3 / 2 : ℝ) : ℂ) = (l : ℂ) + 3 / 2 := by push_cast; rfl
      rw [← this, Complex.Gamma_ofReal]
      exact_mod_cast (Real.Gamma_pos_of_pos hpos).ne'
    simp only [coeffB, pow_zero, mul_one, Complex.regularizedHGFunCoeff]
    rw [show ((Real.Gamma ((l : ℝ) + 3 / 2) : ℝ) : ℂ) = Complex.Gamma ((l : ℂ) + 3 / 2) by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl]
    simp [hgn]
  | succ j ih =>
    have hpos : 0 < (l : ℝ) + 3 / 2 + j := by positivity
    have hne1 : ((l : ℂ) + 3 / 2 + (j : ℂ)) ≠ 0 := by
      have : (((l : ℝ) + 3 / 2 + (j : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast at this; exact this
    have hg_step : Complex.Gamma ((l : ℂ) + 3 / 2 + ((j + 1 : ℕ) : ℂ)) =
        ((l : ℂ) + 3 / 2 + (j : ℂ)) * Complex.Gamma ((l : ℂ) + 3 / 2 + (j : ℂ)) := by
      have : (l : ℂ) + 3 / 2 + ((j + 1 : ℕ) : ℂ) = ((l : ℂ) + 3 / 2 + (j : ℂ)) + 1 := by
        push_cast; ring
      rw [this, Complex.Gamma_add_one]
      exact hne1
    have hne2 : (((j + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hg_ne : Complex.Gamma ((l : ℂ) + 3 / 2 + (j : ℂ)) ≠ 0 := by
      have : (l : ℂ) + 3 / 2 + (j : ℂ) = (((l : ℝ) + 3 / 2 + j : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.Gamma_ofReal]
      exact_mod_cast (Real.Gamma_pos_of_pos hpos).ne'
    have hcoeff_step :
        Complex.regularizedHGFunCoeff 0 {(l : ℂ) + 3 / 2} (j + 1) =
          Complex.regularizedHGFunCoeff 0 {(l : ℂ) + 3 / 2} j /
            (((j + 1 : ℕ) : ℂ) * ((l : ℂ) + 3 / 2 + (j : ℂ))) := by
      simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
        Multiset.map_singleton, Multiset.prod_singleton, one_div]
      rw [hg_step, Nat.factorial_succ]
      push_cast
      field_simp [hne1, hne2, hg_ne]
    rw [coeffB, Complex.ofReal_mul, ih, hcoeff_step, pow_succ]
    push_cast
    field_simp [hne1, hne2]
    ring

/-! Exact polynomial Laplacian identity `Δ(r^{2(j+1)} h_l) = 2(j+1)(2l + 2(j+1) + 1) r^{2j} h_l`. -/

lemma pderiv_r2 (i : Fin 3) : pderiv i r2 = 2 * X i := by
  fin_cases i <;> simp [r2]

lemma pderiv_r2_pow (i : Fin 3) (k : ℕ) :
    pderiv i (r2 ^ k) = (2 * (k : ℝ)) • (r2 ^ (k - 1) * X i) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pderiv_pow, pderiv_r2]
    simp only [Nat.add_sub_cancel, Algebra.smul_def, map_mul,
      map_natCast, map_ofNat]
    push_cast; ring

lemma lap_r2_pow_mul {l : ℕ} {h : Poly} (hh : h.IsHomogeneous l) (hlap : lap h = 0) (j : ℕ) :
    lap (r2 ^ (j + 1) * h) =
      (2 * ((j + 1 : ℕ) : ℝ) * (2 * (l : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1)) • (r2 ^ j * h) := by
  have hd1 (i : Fin 3) :
      pderiv i (r2 ^ (j + 1) * h) =
        (2 * ((j + 1 : ℕ) : ℝ)) • (r2 ^ j * X i * h) + r2 ^ (j + 1) * pderiv i h := by
    rw [pderiv_mul, pderiv_r2_pow]
    simp only [Nat.add_sub_cancel, smul_mul_assoc]
  have hd2 (i : Fin 3) :
      pderiv i (pderiv i (r2 ^ (j + 1) * h)) =
        (2 * ((j + 1 : ℕ) : ℝ) * 2 * (j : ℝ)) • (r2 ^ (j - 1) * (X i ^ 2) * h) +
        (2 * ((j + 1 : ℕ) : ℝ)) • (r2 ^ j * h) +
        (4 * ((j + 1 : ℕ) : ℝ)) • (r2 ^ j * (X i * pderiv i h)) +
        r2 ^ (j + 1) * pderiv i (pderiv i h) := by
    rw [hd1 i, map_add, Derivation.map_smul, pderiv_mul, pderiv_mul, pderiv_r2_pow,
      pderiv_X_self, pderiv_mul, pderiv_r2_pow]
    simp only [Nat.add_sub_cancel, mul_one, Algebra.smul_def, map_mul, map_natCast, map_ofNat]
    cases j with
    | zero => simp; ring
    | succ j => simp [pow_succ]; ring
  have heuler : X 0 * pderiv 0 h + X 1 * pderiv 1 h + X 2 * pderiv 2 h = (l : ℝ) • h := by
    have hE := hh.sum_X_mul_pderiv
    rw [Fin.sum_univ_three] at hE
    simpa [Algebra.smul_def] using hE
  have hsq_sum :
      r2 ^ (j - 1) * X 0 ^ 2 * h + r2 ^ (j - 1) * X 1 ^ 2 * h + r2 ^ (j - 1) * X 2 ^ 2 * h =
        r2 ^ (j - 1) * r2 * h := by
    unfold r2; ring
  have hrad_j : (j : ℝ) • (r2 ^ (j - 1) * r2 * h) = (j : ℝ) • (r2 ^ j * h) := by
    cases j with
    | zero => simp
    | succ j => simp [pow_succ]
  unfold lap
  rw [hd2 0, hd2 1, hd2 2]
  have hsum :
      (2 * ((j + 1 : ℕ) : ℝ) * 2 * (j : ℝ)) •
          (r2 ^ (j - 1) * X 0 ^ 2 * h + r2 ^ (j - 1) * X 1 ^ 2 * h + r2 ^ (j - 1) * X 2 ^ 2 * h) +
      (3 * (2 * ((j + 1 : ℕ) : ℝ))) • (r2 ^ j * h) +
      (4 * ((j + 1 : ℕ) : ℝ)) • (r2 ^ j * (X 0 * pderiv 0 h + X 1 * pderiv 1 h + X 2 * pderiv 2 h)) +
      r2 ^ (j + 1) * (pderiv 0 (pderiv 0 h) + pderiv 1 (pderiv 1 h) + pderiv 2 (pderiv 2 h)) =
      (2 * ((j + 1 : ℕ) : ℝ) * (2 * (l : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1)) • (r2 ^ j * h) := by
    have hlap0 : pderiv 0 (pderiv 0 h) + pderiv 1 (pderiv 1 h) + pderiv 2 (pderiv 2 h) = 0 := hlap
    rw [hsq_sum, heuler, hlap0, mul_zero, add_zero, mul_smul_comm]
    have h1 : (2 * ((j + 1 : ℕ) : ℝ) * 2 * (j : ℝ)) • (r2 ^ (j - 1) * r2 * h) =
        (4 * ((j + 1 : ℕ) : ℝ) * (j : ℝ)) • (r2 ^ j * h) := by
      have : (2 * ((j + 1 : ℕ) : ℝ) * 2 * (j : ℝ)) = (4 * ((j + 1 : ℕ) : ℝ)) * (j : ℝ) := by ring
      rw [this, mul_smul, hrad_j, ← mul_smul]
    rw [h1, ← mul_smul, ← add_smul, ← add_smul]
    congr 1; push_cast; ring
  rw [← hsum]
  simp only [smul_add, mul_add]
  module

/-- Build the homogeneous degree-`n` Helmholtz polynomial from a harmonic sequence `H`. -/
def helmPoly (μ : ℝ) (H : ℕ → Poly) (n : ℕ) : Poly :=
  ∑ j ∈ Finset.range (n / 2 + 1), coeffB (n - 2 * j) μ j • (r2 ^ j * H (n - 2 * j))

lemma helmPoly_hom (μ : ℝ) {H : ℕ → Poly}
    (hH : ∀ l, (H l).IsHomogeneous l) (n : ℕ) :
    (helmPoly μ H n).IsHomogeneous n := by
  unfold helmPoly
  refine IsHomogeneous.sum (Finset.range (n / 2 + 1)) _ n fun j hj => ?_
  have hj' : 2 * j ≤ n := by have := Finset.mem_range.mp hj; omega
  have h1 := r2_pow_mul_hom j (hH (n - 2 * j))
  rw [show 2 * j + (n - 2 * j) = n by omega] at h1
  rw [Algebra.smul_def]
  simpa using (isHomogeneous_C (Fin 3) (coeffB (n - 2 * j) μ j)).mul h1

lemma lap_helmPoly (μ : ℝ) {H : ℕ → Poly}
    (hH : ∀ l, (H l).IsHomogeneous l ∧ lap (H l) = 0) (n : ℕ) :
    lap (helmPoly μ H (n + 2)) = μ • helmPoly μ H n := by
  unfold helmPoly
  have hlen : (n + 2) / 2 + 1 = n / 2 + 1 + 1 := by omega
  have hlap_sum : ∀ (s : Finset ℕ) (f : ℕ → Poly),
      lap (∑ i ∈ s, f i) = ∑ i ∈ s, lap (f i) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp [lap]
    | insert a s ha ih => rw [Finset.sum_insert ha, lap_add, ih, Finset.sum_insert ha]
  conv_lhs => rw [hlen, Finset.sum_range_succ']
  rw [lap_add]
  have h1 := hlap_sum (Finset.range (n / 2 + 1)) fun k =>
    coeffB (n + 2 - 2 * (k + 1)) μ (k + 1) • (r2 ^ (k + 1) * H (n + 2 - 2 * (k + 1)))
  rw [h1]
  simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul, lap_smul, (hH (n + 2)).2, smul_zero,
    add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdeg : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
  rw [hdeg, lap_r2_pow_mul (hH (n - 2 * j)).1 (hH (n - 2 * j)).2 j, smul_smul, smul_smul]
  congr 1
  rw [mul_comm (coeffB (n - 2 * j) μ (j + 1))]
  exact coeffB_step (n - 2 * j) j μ

lemma almansi_unique (n : ℕ) {h₁ h₂ : ℕ → Poly}
    (hh₁ : ∀ j, (h₁ j).IsHomogeneous (n - 2 * j) ∧ lap (h₁ j) = 0)
    (hh₂ : ∀ j, (h₂ j).IsHomogeneous (n - 2 * j) ∧ lap (h₂ j) = 0)
    (he : ∑ j ∈ Finset.range (n / 2 + 1), r2 ^ j * h₁ j =
          ∑ j ∈ Finset.range (n / 2 + 1), r2 ^ j * h₂ j) :
    ∀ j ≤ n / 2, h₁ j = h₂ j := by
  induction n using Nat.strong_induction_on generalizing h₁ h₂ with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have hlen : n / 2 + 1 = (n - 2) / 2 + 1 + 1 := by omega
      conv at he =>
        rw [hlen]
        lhs; rw [Finset.sum_range_succ']
      conv at he =>
        rhs; rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul] at he
      have hrw (h : ℕ → Poly) :
          ∑ j ∈ Finset.range ((n - 2) / 2 + 1), r2 ^ (j + 1) * h (j + 1) =
            r2 * ∑ j ∈ Finset.range ((n - 2) / 2 + 1), r2 ^ j * h (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
      rw [hrw h₁, hrw h₂, add_comm _ (h₁ 0), add_comm _ (h₂ 0)] at he
      have hq_hom (h : ℕ → Poly) (hh : ∀ j, (h j).IsHomogeneous (n - 2 * j) ∧ lap (h j) = 0) :
          (∑ j ∈ Finset.range ((n - 2) / 2 + 1), r2 ^ j * h (j + 1)).IsHomogeneous (n - 2) := by
        refine IsHomogeneous.sum (Finset.range ((n - 2) / 2 + 1)) _ (n - 2) fun j hj => ?_
        have hj' : 2 * j ≤ n - 2 := by have := Finset.mem_range.mp hj; omega
        have h1 := r2_pow_mul_hom j (hh (j + 1)).1
        rw [show 2 * j + (n - 2 * (j + 1)) = n - 2 by omega] at h1
        exact h1
      have hsp := split_form_unique n hn (h₁ := ⟨h₁ 0, by simpa using (hh₁ 0).1⟩)
        (h₂ := ⟨h₂ 0, by simpa using (hh₂ 0).1⟩)
        (q₁ := ⟨_, hq_hom h₁ hh₁⟩) (q₂ := ⟨_, hq_hom h₂ hh₂⟩)
        (mem_harm_iff.mpr (hh₁ 0).2) (mem_harm_iff.mpr (hh₂ 0).2) (Subtype.ext he)
      have h0_eq : h₁ 0 = h₂ 0 := congrArg Subtype.val hsp.1
      have hq_eq : ∑ j ∈ Finset.range ((n - 2) / 2 + 1), r2 ^ j * h₁ (j + 1) =
                   ∑ j ∈ Finset.range ((n - 2) / 2 + 1), r2 ^ j * h₂ (j + 1) :=
        congrArg Subtype.val hsp.2
      have hrec := ih (n - 2) (by omega)
        (fun j => by simpa [show n - 2 * (j + 1) = n - 2 - 2 * j by omega] using hh₁ (j + 1))
        (fun j => by simpa [show n - 2 * (j + 1) = n - 2 - 2 * j by omega] using hh₂ (j + 1))
        hq_eq
      intro j hj
      cases j with
      | zero => exact h0_eq
      | succ j => exact hrec j (by omega)
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      have hlen : n / 2 = 0 := by omega
      simpa [hlen] using he

/-- Every sequence of homogeneous polynomials `P n ∈ Form n` with `lap P (n + 2) = μ • P n`
is uniquely given by `helmPoly μ H n` where `H l` is the harmonic leading term of `P l`. -/
theorem helmPoly_unique (μ : ℝ) {P : ℕ → Poly}
    (hhom : ∀ n, (P n).IsHomogeneous n)
    (hhelm : ∀ n, lap (P (n + 2)) = μ • P n) :
    ∃! H : ℕ → Poly,
      (∀ l, (H l).IsHomogeneous l ∧ lap (H l) = 0) ∧
      (∀ n, P n = helmPoly μ H n) := by
  have hpick : ∀ l : ℕ, ∃ h : Poly, h.IsHomogeneous l ∧ lap h = 0 ∧
      ∃ q : Poly, q.IsHomogeneous (l - 2) ∧ (2 ≤ l → P l = h + r2 * q) ∧ (l < 2 → P l = h) := by
    intro l
    by_cases hl : 2 ≤ l
    · obtain ⟨h, q, hh, he⟩ := split_form l hl ⟨P l, hhom l⟩
      exact ⟨h.1, h.2, mem_harm_iff.mp hh, q.1, q.2, fun _ => congrArg Subtype.val he,
        fun h' => by omega⟩
    · have hlap0 : lap (P l) = 0 := by
        have : l = 0 ∨ l = 1 := by omega
        rcases this with rfl | rfl
        · rw [eq_C_of_hom_zero (hhom 0)]; simp [lap]
        · unfold lap
          have hpd (i : Fin 3) : pderiv i (pderiv i (P 1)) = 0 := by
            have h0' : (pderiv i (P 1)).IsHomogeneous 0 := by simpa using (hhom 1).pderiv (i := i)
            rw [eq_C_of_hom_zero h0']; simp
          simp [hpd]
      exact ⟨P l, hhom l, hlap0, 0, isHomogeneous_zero _ _ _, fun h' => by omega, fun _ => rfl⟩
  choose H hH_hom hH_lap Q _ hQ1 hQ2 using hpick
  have hH_spec : ∀ l, (H l).IsHomogeneous l ∧ lap (H l) = 0 := fun l => ⟨hH_hom l, hH_lap l⟩
  have heq : ∀ n, P n = helmPoly μ H n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : 2 ≤ n
      · have hlap_eq : lap (P n) = lap (helmPoly μ H n) := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          rw [hhelm m, ih m (by omega), lap_helmPoly μ hH_spec m]
        have hlap_dif : lap (P n - helmPoly μ H n) = 0 := by
          rw [sub_eq_add_neg, lap_add, ← neg_one_smul ℝ (helmPoly μ H n), lap_smul,
            neg_one_smul, ← sub_eq_add_neg, hlap_eq, sub_self]
        have hP_lead : P n = H n + r2 * Q n := hQ1 n hn
        have hH_lead : ∃ qH : Poly, helmPoly μ H n = H n + r2 * qH := by
          unfold helmPoly
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          have hlen : (m + 2) / 2 + 1 = m / 2 + 1 + 1 := by omega
          rw [hlen, Finset.sum_range_succ']
          simp only [Nat.mul_zero, Nat.sub_zero, coeffB_zero, one_smul, pow_zero, one_mul,
            add_comm _ (H (m + 2))]
          refine ⟨∑ j ∈ Finset.range (m / 2 + 1),
              coeffB (m - 2 * j) μ (j + 1) • (r2 ^ j * H (m - 2 * j)), ?_⟩
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hdeg : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
          rw [hdeg, pow_succ']; simp only [Algebra.smul_def]; ring
        obtain ⟨qH, hqH⟩ := hH_lead
        have hdif_eq : P n - helmPoly μ H n = r2 * (Q n - qH) := by
          rw [hP_lead, hqH]; ring
        have hap : apolar (r2 * (Q n - qH)) (r2 * (Q n - qH)) = 0 := by
          rw [apolar_r2_mul, ← hdif_eq, hlap_dif]; simp [apolar]
        have hr0 := apolar_self_eq_zero hap
        exact sub_eq_zero.mp (by rw [hdif_eq, hr0])
      · have hlen : n / 2 = 0 := by omega
        simpa [helmPoly, hlen, coeffB_zero] using hQ2 n (by omega)
  refine ⟨H, ⟨hH_spec, heq⟩, ?_⟩
  rintro H' ⟨hH'_spec, heq'⟩
  funext l
  have hsum : ∑ j ∈ Finset.range (l / 2 + 1), r2 ^ j * (coeffB (l - 2 * j) μ j • H' (l - 2 * j)) =
              ∑ j ∈ Finset.range (l / 2 + 1), r2 ^ j * (coeffB (l - 2 * j) μ j • H (l - 2 * j)) := by
    have := (heq' l).symm.trans (heq l)
    unfold helmPoly at this
    simpa only [mul_smul_comm] using this
  have hsmul_hom {c : ℝ} {d : ℕ} {p : Poly} (hp : p.IsHomogeneous d) :
      (c • p).IsHomogeneous d := by
    rw [Algebra.smul_def]
    simpa using (isHomogeneous_C (Fin 3) c).mul hp
  have huniq := almansi_unique l
    (fun j => ⟨hsmul_hom (hH'_spec (l - 2 * j)).1, by rw [lap_smul, (hH'_spec (l - 2 * j)).2, smul_zero]⟩)
    (fun j => ⟨hsmul_hom (hH_spec (l - 2 * j)).1, by rw [lap_smul, (hH_spec (l - 2 * j)).2, smul_zero]⟩)
    hsum 0 (Nat.zero_le _)
  simpa [coeffB_zero] using huniq

end Heat.Helmholtz.SolidHarmonic
