module

public import Heat.Flows.RayReach
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! Unconditional unit-disk conformal-lens margin (`prop:reach(2)`), closing
the `Re(g(w)) < 0` branch complementary to `Heat.Flows.RayReach.lens_margin_nonneg`,
plus complex-ball containment, real ray bijection, and holomorphicity of the
lens map `g(w) = 1 - (1 - w)^ε` on the open unit disk `𝔻`. -/

noncomputable section
namespace Heat.Global.RayReach
open Real Filter Set Heat.Flows Heat.Flows.RayReach
open scoped Topology

/-- Complex Euclidean norm squared `∑ |z_i - X_i|²` centered at a real point `X`. -/
def cDistSq (z : Fin 3 → ℂ) (X : Point) : ℝ :=
  ∑ i : Fin 3, ‖z i - (X i : ℂ)‖ ^ 2

/-- Embedding of a real point into `ℂ³`. -/
def toC (x : Point) : Fin 3 → ℂ := fun i => (x i : ℂ)

/-- Complex point `ξ + d(θ) g(w) θ` along the lens ray (`prop:reach(2)`). -/
def lensPoint (R : ℝ) (ξ θ : Point) (w : ℂ) : Fin 3 → ℂ :=
  fun i => (ξ i : ℂ) + (rayDist R ξ θ : ℂ) * lensMap (lensEps R ξ) w * (θ i : ℂ)

private lemma lens_pow_polar {ε : ℝ} (hε : 0 < ε)
    {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ‖1 - w‖ ∧
    ‖1 - w‖ < 2 ∧
    |(1 - w).arg| ≤ π / 2 ∧
    ((1 - w) ^ (ε : ℂ)).re = ‖1 - w‖ ^ ε * cos (ε * (1 - w).arg) ∧
    ((1 - w) ^ (ε : ℂ)).im = ‖1 - w‖ ^ ε * sin (ε * (1 - w).arg) ∧
    |sin (ε * (1 - w).arg)| ≤ ε * (π / 2) := by
  have hre_pos : 0 < (1 - w).re := by
    have : w.re ≤ ‖w‖ := Complex.re_le_norm w
    change 0 < 1 - w.re; linarith
  have harg_abs : |(1 - w).arg| ≤ π / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr hre_pos.le
  have h1w_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (by
    intro hz
    have : (1 - w).re = 0 := by rw [hz]; rfl
    linarith)
  have h1w_lt2 : ‖1 - w‖ < 2 := by
    calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le 1 w
      _ = 1 + ‖w‖ := by rw [norm_one]
      _ < 2 := by linarith
  have hpow : (1 - w) ^ (ε : ℂ) =
      ((‖1 - w‖ ^ ε : ℝ) : ℂ) *
        (((cos (ε * (1 - w).arg) : ℝ) : ℂ) +
         ((sin (ε * (1 - w).arg) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (norm_pos_iff.mp h1w_pos)]
    have hlog : Complex.log (1 - w) * (ε : ℂ) =
        ((ε * log ‖1 - w‖ : ℝ) : ℂ) + ((ε * (1 - w).arg : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.log_re, mul_comm]
      · simp [Complex.log_im, mul_comm]
    rw [hlog, Complex.exp_add, ← Complex.ofReal_exp, rpow_def_of_pos h1w_pos,
      mul_comm (log ‖1 - w‖) ε, Complex.exp_ofReal_mul_I]
  have hpow_re : ((1 - w) ^ (ε : ℂ)).re = ‖1 - w‖ ^ ε * cos (ε * (1 - w).arg) := by
    rw [hpow]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im]
    ring
  have hpow_im : ((1 - w) ^ (ε : ℂ)).im = ‖1 - w‖ ^ ε * sin (ε * (1 - w).arg) := by
    rw [hpow]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im]
    ring
  have hsin_le : |sin (ε * (1 - w).arg)| ≤ ε * (π / 2) := by
    calc |sin (ε * (1 - w).arg)| ≤ |ε * (1 - w).arg| := abs_sin_le_abs
      _ = ε * |(1 - w).arg| := by rw [abs_mul, abs_of_pos hε]
      _ ≤ ε * (π / 2) := by gcongr
  exact ⟨h1w_pos, h1w_lt2, harg_abs, hpow_re, hpow_im, hsin_le⟩

private lemma euclNorm_tri (u v : Point) :
    euclNorm (u + v) ≤ euclNorm u + euclNorm v := by
  rw [← sq_le_sq₀ (euclNorm_nonneg _) (add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _)),
    add_sq, euclNorm_sq, euclNorm_sq, euclNorm_sq]
  have hcs : u ⬝ᵥ v ≤ euclNorm u * euclNorm v := by
    have hsq : (u ⬝ᵥ v) ^ 2 ≤ normSq u * normSq v := by
      simp only [normSq, dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
        sq_nonneg (u 0 * v 2 - u 2 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1)]
    have hm : (u ⬝ᵥ v) ^ 2 ≤ (euclNorm u * euclNorm v) ^ 2 := by
      rw [mul_pow, euclNorm_sq, euclNorm_sq]; exact hsq
    exact le_of_abs_le ((sq_le_sq.mp hm).trans_eq
      (abs_of_nonneg (mul_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _))))
  have hd : normSq (u + v) = normSq u + 2 * (u ⬝ᵥ v) + normSq v := by
    simp only [normSq, add_dotProduct, dotProduct_add, dotProduct_comm v u]; ring
  linarith

private lemma euclNorm_smul_eq (c : ℝ) (u : Point) :
    euclNorm (c • u) = |c| * euclNorm u := by
  unfold euclNorm normSq
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    show c * c = c ^ 2 by ring, sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs]

private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    exp u - 1 ≤ 2 * u := by
  -- exp u ≤ 1 + u + u^2 ≤ 1 + 2u for 0 ≤ u ≤ 1 via Real.exp_bound (n = 2).
  have hbd := Real.exp_bound (by rw [abs_of_nonneg hu0]; exact hu1 : |u| ≤ 1)
    (show (0 : ℕ) < 2 by norm_num)
  have hsum : ∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℝ) = 1 + u := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hbd
  have habs : exp u - (1 + u) ≤ |exp u - (1 + u)| := le_abs_self _
  have htail : |u| ^ 2 * ((2 + 1 : ℕ) / ((2 : ℕ).factorial * (2 : ℕ))) ≤ u := by
    rw [abs_of_nonneg hu0]
    norm_num
    nlinarith
  linarith

/-- Unconditional unit-disk conformal-lens margin (`prop:reach(2)`), covering
both `Re(g(w)) ≥ 0` and `Re(g(w)) < 0`: for every `ξ ∈ B_R(0)`, `θ ∈ S²`, and
`w ∈ 𝔻`, the real center `X = ξ + Re(g(w)) d(θ) θ` stays strictly inside `B_R(0)`
and `d(θ) |Im(g(w))| < D(X) / 64`. -/
theorem lens_margin {R : ℝ} {ξ θ : Point} (hR : 0 < R) (hξ : euclNorm ξ < R)
    (hθ : normSq θ = 1) {w : ℂ} (hw : ‖w‖ < 1) :
    let X : Point := ξ + ((lensMap (lensEps R ξ) w).re * rayDist R ξ θ) • θ
    euclNorm X < R ∧
      rayDist R ξ θ * |(lensMap (lensEps R ξ) w).im| < (R - euclNorm X) / 64 := by
  dsimp only
  set ε : ℝ := lensEps R ξ
  set δ : ℝ := R - euclNorm ξ
  set d : ℝ := rayDist R ξ θ
  set t : ℝ := (lensMap ε w).re
  set X : Point := ξ + (t * d) • θ
  have hδ : 0 < δ := sub_pos.mpr hξ
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  have hε_le : ε ≤ 1 / 512 := by
    have : δ ≤ R := by linarith [euclNorm_nonneg ξ]
    unfold ε lensEps; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 512 * R)]; linarith
  have hd_pos : 0 < d := rayDist_pos hR hξ
  have hd_le : d ≤ 2 * R := rayDist_le_two_R hR hξ hθ
  have ⟨h1w_pos, h1w_lt2, _, hpow_re, hpow_im, hsin_le⟩ := lens_pow_polar hε_pos hw
  have hlt_R_of_margin :
      d * |(lensMap ε w).im| < (R - euclNorm X) / 64 → euclNorm X < R := by
    intro hm
    have hnn : 0 ≤ d * |(lensMap ε w).im| := mul_nonneg hd_pos.le (abs_nonneg _)
    linarith
  by_cases ht0 : 0 ≤ t
  · have hm := lens_margin_nonneg hR hξ hθ hw ht0
    exact ⟨hlt_R_of_margin hm, hm⟩
  · push Not at ht0
    have ht_eq : 1 - t = ‖1 - w‖ ^ ε * cos (ε * (1 - w).arg) := by
      change 1 - (1 - ((1 - w) ^ (ε : ℂ)).re) = _
      rw [hpow_re]; ring
    have him_eq : |(lensMap ε w).im| = ‖1 - w‖ ^ ε * |sin (ε * (1 - w).arg)| := by
      change |(0 - ((1 - w) ^ (ε : ℂ)).im)| = _
      rw [zero_sub, abs_neg, hpow_im, abs_mul, abs_of_pos (rpow_pos_of_pos h1w_pos ε)]
    have hpow2_le : ‖1 - w‖ ^ ε ≤ 2 ^ ε :=
      rpow_le_rpow h1w_pos.le h1w_lt2.le hε_pos.le
    have hlog2_le : log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h2eps_le : 2 ^ ε ≤ 1 + 2 * ε := by
      rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hu0 : 0 ≤ log 2 * ε := mul_nonneg (log_nonneg (by norm_num)) hε_pos.le
      have hu1 : log 2 * ε ≤ 1 := by nlinarith
      have he := exp_sub_one_le_two_mul hu0 hu1
      nlinarith
    have hneg_t : -t ≤ 2 * ε := by
      have hcos_le : cos (ε * (1 - w).arg) ≤ 1 := cos_le_one _
      have h1mt : 1 - t ≤ 2 ^ ε := by
        rw [ht_eq]
        calc ‖1 - w‖ ^ ε * cos (ε * (1 - w).arg)
            ≤ ‖1 - w‖ ^ ε * 1 := by gcongr
          _ = ‖1 - w‖ ^ ε := mul_one _
          _ ≤ 2 ^ ε := hpow2_le
      linarith
    have htd_le : |t * d| ≤ δ / 128 := by
      rw [abs_mul, abs_of_neg ht0, abs_of_pos hd_pos]
      calc (-t) * d ≤ (2 * ε) * (2 * R) := by gcongr
        _ = δ / 128 := by
            unfold ε lensEps; have hRne := hR.ne'; field_simp; ring
    have hnormθ : euclNorm θ = 1 := by rw [euclNorm, hθ, sqrt_one]
    have hD_ge : (127 / 128 : ℝ) * δ ≤ R - euclNorm X := by
      have hX_le : euclNorm X ≤ euclNorm ξ + |t * d| := by
        calc euclNorm (ξ + (t * d) • θ)
            ≤ euclNorm ξ + euclNorm ((t * d) • θ) := euclNorm_tri _ _
          _ = euclNorm ξ + |t * d| := by rw [euclNorm_smul_eq, hnormθ, mul_one]
      unfold δ; linarith
    have hlhs : d * |(lensMap ε w).im| ≤ (π / 512) * (1 + 2 * ε) * δ := by
      rw [him_eq]
      calc d * (‖1 - w‖ ^ ε * |sin (ε * (1 - w).arg)|)
          ≤ (2 * R) * ((1 + 2 * ε) * (ε * (π / 2))) := by
            gcongr; exact hpow2_le.trans h2eps_le
        _ = (π / 512) * (1 + 2 * ε) * δ := by
            unfold ε lensEps; have hRne := hR.ne'; field_simp; ring
    have hconst : (π / 512) * (1 + 2 * ε) < (127 / 128) / 64 := by
      have hpi : π < 4 := pi_lt_four
      have : (π / 512) * (1 + 2 * ε) < (4 / 512) * (1 + 2 / 512) := by
        nlinarith
      linarith
    have hm : d * |(lensMap ε w).im| < (R - euclNorm X) / 64 := by
      calc d * |(lensMap ε w).im|
          ≤ (π / 512) * (1 + 2 * ε) * δ := hlhs
        _ < ((127 / 128) / 64) * δ := mul_lt_mul_of_pos_right hconst hδ
        _ = ((127 / 128) * δ) / 64 := by ring
        _ ≤ (R - euclNorm X) / 64 := by gcongr
    exact ⟨hlt_R_of_margin hm, hm⟩

/-- The complex lens point `ξ + d(θ) g(w) θ` lies inside the complex ball
`B^ℂ_{D(X)/64}(X)` (hence `B^ℂ_{D(X)/32}(X)`) centered at
`X = ξ + Re(g(w)) d(θ) θ` for every `w ∈ 𝔻` and `θ ∈ S²`. -/
theorem lens_complex_ball {R : ℝ} {ξ θ : Point} (hR : 0 < R) (hξ : euclNorm ξ < R)
    (hθ : normSq θ = 1) {w : ℂ} (hw : ‖w‖ < 1) :
    let X : Point := ξ + ((lensMap (lensEps R ξ) w).re * rayDist R ξ θ) • θ
    euclNorm X < R ∧ cDistSq (lensPoint R ξ θ w) X < ((R - euclNorm X) / 64) ^ 2 := by
  dsimp only
  obtain ⟨hX, hm⟩ := lens_margin hR hξ hθ hw
  refine ⟨hX, ?_⟩
  set d : ℝ := rayDist R ξ θ
  set g : ℂ := lensMap (lensEps R ξ) w
  set X : Point := ξ + (g.re * d) • θ
  have hdiff (i : Fin 3) : lensPoint R ξ θ w i - (X i : ℂ) = ((d * g.im * θ i : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [lensPoint, X, g, d, mul_comm, mul_left_comm]
    · simp [lensPoint, X, g, d, mul_comm, mul_left_comm]
  have hsq : cDistSq (lensPoint R ξ θ w) X = (d * |g.im|) ^ 2 := by
    unfold cDistSq
    have hterm (i : Fin 3) : ‖lensPoint R ξ θ w i - (X i : ℂ)‖ ^ 2 = (d * g.im) ^ 2 * θ i ^ 2 := by
      rw [hdiff i, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hθ1 : ∑ i : Fin 3, θ i ^ 2 = 1 := by
      simpa [normSq, dotProduct, Fin.sum_univ_three, sq] using hθ
    rw [hθ1, mul_one, mul_pow, ← sq_abs g.im, ← mul_pow]
  rw [hsq]
  exact sq_lt_sq' (by
    have hD : 0 < R - euclNorm X := sub_pos.mpr hX
    have hd0 : 0 ≤ d := (rayDist_pos (θ := θ) hR hξ).le
    linarith [mul_nonneg hd0 (abs_nonneg g.im)]) hm

/-- Real-axis values of `g` vanish in the imaginary part and keep `r ∈ [0, d)`. -/
theorem lens_real_eq {ε r d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hr0 : 0 ≤ r) (hr : r < d) :
    0 ≤ lensInv ε r d ∧ lensInv ε r d < 1 ∧
      lensMap ε (lensInv ε r d : ℂ) = ((r / d : ℝ) : ℂ) := by
  have hs0 : 0 < 1 - r / d := sub_pos.mpr ((div_lt_one hd).mpr hr)
  have hs1 : 1 - r / d ≤ 1 := by linarith [div_nonneg hr0 hd.le]
  have hpow_pos : 0 < (1 - r / d) ^ ε⁻¹ := rpow_pos_of_pos hs0 _
  have hpow_le : (1 - r / d) ^ ε⁻¹ ≤ 1 := rpow_le_one hs0.le hs1 (inv_nonneg.mpr hε.le)
  refine ⟨by unfold lensInv; linarith, by unfold lensInv; linarith, ?_⟩
  have h1 : (1 : ℂ) - (lensInv ε r d : ℂ) = (((1 - r / d) ^ ε⁻¹ : ℝ) : ℂ) := by
    unfold lensInv; push_cast; ring
  unfold lensMap
  rw [h1, ← Complex.ofReal_cpow hpow_pos.le, ← rpow_mul hs0.le,
    inv_mul_cancel₀ hε.ne', rpow_one]
  push_cast; ring

/-- The conformal-lens map `g(w) = 1 - (1 - w)^ε` is complex-analytic on `𝔻`. -/
theorem lensMap_analyticOn {ε : ℝ} : AnalyticOnNhd ℂ (lensMap ε) {w : ℂ | ‖w‖ < 1} := by
  have hopen : IsOpen {w : ℂ | ‖w‖ < 1} := isOpen_lt continuous_norm continuous_const
  have hd : DifferentiableOn ℂ (lensMap ε) {w : ℂ | ‖w‖ < 1} := by
    intro w hw
    have hw1 : ‖w‖ < 1 := hw
    have hre : 0 < (1 - w).re := by
      have : w.re ≤ ‖w‖ := Complex.re_le_norm w
      change 0 < 1 - w.re; linarith
    have hmem : 1 - w ∈ Complex.slitPlane := Or.inl hre
    have hsub : DifferentiableAt ℂ (fun z : ℂ => 1 - z) w :=
      (differentiableAt_const (1 : ℂ)).sub differentiableAt_id
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (1 - z) ^ (ε : ℂ)) w :=
      hsub.cpow (differentiableAt_const (ε : ℂ)) hmem
    exact ((differentiableAt_const (1 : ℂ)).sub hpow).differentiableWithinAt
  exact hd.analyticOnNhd hopen

/-- The ray-coordinate map `w(r, d)` inverts `g` on `[0, 1)`. -/
theorem lensInv_lensMap {ε : ℝ} (hε : 0 < ε) {w : ℝ} (hw1 : w < 1) :
    lensInv ε ((lensMap ε (w : ℂ)).re) 1 = w := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hre : (lensMap ε (w : ℂ)).re = 1 - (1 - w) ^ ε := by
    unfold lensMap
    have h1 : (1 : ℂ) - (w : ℂ) = ((1 - w : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_cpow h1w.le]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_re]
  rw [hre, lensInv, div_one, show 1 - (1 - (1 - w) ^ ε) = (1 - w) ^ ε by ring,
    ← rpow_mul h1w.le, mul_inv_cancel₀ hε.ne', rpow_one]
  ring

end Heat.Global.RayReach
