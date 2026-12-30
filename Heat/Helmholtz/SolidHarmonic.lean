module

public import Heat.Helmholtz.SolidHarmonicSphere
public import Heat.Helmholtz.Criterion
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-! Solid-harmonic Helmholtz expansion on `B_R(0)` (`paper/heat1861.tex:465`):
every real-analytic Helmholtz germ `Δf = μ f` at `0` extends to `ball 0 R` if and only if
its unique solid-harmonic coefficients `H_l` satisfy `limsup_l ‖H_l‖_{L²(S²)}^{1/l} ≤ 1/R`,
in which case `f(x) = ∑_{l=0}^∞ H_l(x) B_l(μ |x|²)` converges throughout `ball 0 R`
and determines `H_l` uniquely. -/

noncomputable section
namespace Heat.Helmholtz.SolidHarmonic
open Flows Real Set Filter MeasureTheory BigOperators
open scoped Topology Matrix ENNReal

/-! Polynomial representation of homogeneous Taylor pieces `Taylor.piece P n`. -/

def stdBasis (i : Fin 3) : Point := Pi.single i 1

lemma point_eq_sum_basis (x : Point) : x = ∑ i : Fin 3, x i • stdBasis i := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- The homogeneous degree-`n` multivariate polynomial representing `Taylor.piece P n`. -/
def polyOfPiece (P : Taylor.Jets) (n : ℕ) : Poly :=
  ∑ f : Fin n → Fin 3,
    MvPolynomial.C (P n (fun k => stdBasis (f k))) * ∏ k : Fin n, MvPolynomial.X (f k)

lemma polyOfPiece_hom (P : Taylor.Jets) (n : ℕ) : (polyOfPiece P n).IsHomogeneous n := by
  unfold polyOfPiece
  refine MvPolynomial.IsHomogeneous.sum (Finset.univ : Finset (Fin n → Fin 3)) _ n fun f _ => ?_
  have hp : (∏ k : Fin n, (MvPolynomial.X (f k) : Poly)).IsHomogeneous n := by
    have := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun k : Fin n => (MvPolynomial.X (f k) : Poly)) (fun _ => 1)
      (fun k _ => MvPolynomial.isHomogeneous_X ℝ (f k))
    simpa using this
  simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (P n (fun k => stdBasis (f k)))).mul hp

lemma realize_polyOfPiece (P : Taylor.Jets) (n : ℕ) (x : Point) :
    realize (polyOfPiece P n) x = Taylor.piece P n x := by
  unfold realize polyOfPiece Taylor.piece Taylor.diag
  rw [map_sum]
  have h1 : (P n) (fun _ => x) = (P n) (fun _ => ∑ i : Fin 3, x i • stdBasis i) := by
    congr 1; funext _; exact point_eq_sum_basis x
  change ∑ f : Fin n → Fin 3, MvPolynomial.eval x
    (MvPolynomial.C (P n (fun k => stdBasis (f k))) * ∏ k : Fin n, MvPolynomial.X (f k)) = P n (fun _ => x)
  rw [h1]
  change _ = (P n).toMultilinearMap (fun _ => ∑ i : Fin 3, x i • stdBasis i)
  rw [MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  simp only [MvPolynomial.eval_X]
  rw [show (fun i : Fin n => x (f i) • stdBasis (f i)) =
      fun i : Fin n => x (f i) • stdBasis (f i) from rfl]
  rw [(P n).toMultilinearMap.map_smul_univ (fun i => x (f i)) (fun i => stdBasis (f i))]
  simp [smul_eq_mul, mul_comm]

/-- A local Helmholtz germ at `0` forces `lap (polyOfPiece P (n+2)) = μ • polyOfPiece P n`. -/
theorem polyOfPiece_helm {f : Scalar} {P : Taylor.Jets} {μ : ℝ}
    (hP : HasFPowerSeriesAt f P 0) (he : ∀ᶠ y in 𝓝 0, laplacian f y = μ * f y) (n : ℕ) :
    lap (polyOfPiece P (n + 2)) = μ • polyOfPiece P n := by
  rw [MvPolynomial.funext_iff]
  intro x
  -- Compare coefficients of t^n in t^2 Δ(f(t x)) = t^2 μ f(t x)
  have hG : ∃ R > 0, Taylor.Growth P R := by
    have hP' := hP
    obtain ⟨r₁, hr₁⟩ := hP'
    obtain ⟨r₂, hr₂, hball⟩ := Metric.eventually_nhds_iff.mp he
    have hr1_pos : (0 : ℝ≥0∞) < r₁ := hr₁.r_pos
    let R₁ : ℝ := if r₁ = ⊤ then 1 else r₁.toReal / 2
    have hR1_pos : 0 < R₁ := by
      unfold R₁; split_ifs with h
      · exact one_pos
      · have := ENNReal.toReal_pos hr1_pos.ne' h; linarith
    have hR1_lt : ENNReal.ofReal R₁ < r₁ := by
      unfold R₁; split_ifs with h
      · rw [h]; exact ENNReal.ofReal_lt_top
      · have hp : 0 < r₁.toReal := ENNReal.toReal_pos hr1_pos.ne' h
        conv_rhs => rw [← ENNReal.ofReal_toReal h]
        exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr (by linarith)
    let R : ℝ := min R₁ (r₂ / 2)
    have hR : 0 < R := lt_min hR1_pos (by linarith)
    have hsub_e : ball 0 R ⊆ Metric.eball (0 : Point) r₁ := by
      intro y hy
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      have hsq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < R ^ 2 := by
        simpa [ball, dot₃, sq] using (Taylor.ball_zero.mp hy).2
      have h0 : y 0 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
      have h1 : y 1 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]
      have h2 : y 2 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      have hnorm : ‖y‖ < R := (pi_norm_lt_iff hR).mpr fun i => by
        rw [Real.norm_eq_abs]
        have hi : y i ^ 2 < R ^ 2 := by
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        have := sq_lt_sq.mp hi
        simpa [abs_of_pos hR] using this
      exact (ENNReal.ofReal_lt_ofReal_iff hR1_pos).mpr
        (hnorm.trans_le (min_le_left _ _)) |>.trans hR1_lt
    have hsub_m : ball 0 R ⊆ Metric.ball (0 : Point) r₂ := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < R ^ 2 := by
        simpa [ball, dot₃, sq] using (Taylor.ball_zero.mp hy).2
      have h0 : y 0 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
      have h1 : y 1 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]
      have h2 : y 2 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      refine (pi_norm_lt_iff hr₂).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      have hi : y i ^ 2 < R ^ 2 := by
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      have := sq_lt_sq.mp hi
      simp only [abs_of_pos hR] at this
      linarith [min_le_right R₁ (r₂ / 2)]
    have heig : EigenOn (ball 0 R) f μ :=
      ⟨fun y hy => (hr₁.analyticAt_of_mem (hsub_e hy)).contDiffAt.contDiffWithinAt,
       fun y hy => hball (hsub_m hy)⟩
    exact ⟨R, hR, Taylor.necessary heig hP⟩
  obtain ⟨R, hR, hGR⟩ := hG
  obtain ⟨ρ, hρ0, hρR⟩ := exists_between hR
  have hmem : ∀ t : ℝ, |t| ≤ ρ / (√(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 1) → t • x ∈ ball 0 R := by
    intro t ht
    let s := √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 1
    have hs : 0 < s := by positivity
    rw [Taylor.ball_zero]
    refine ⟨hR, ?_⟩
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq, dot₃]
    have hxn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ s ^ 2 := by
      have : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
      nlinarith [Real.sq_sqrt this, Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)]
    have ht2 : t ^ 2 * s ^ 2 ≤ ρ ^ 2 := by
      have h1 : |t| * s ≤ ρ := (le_div_iff₀ hs).mp ht
      have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ |t| * s) h1 2
      simpa [mul_pow, sq_abs] using h2
    nlinarith [sq_nonneg t]
  let ε := ρ / (√(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 1)
  have hε : 0 < ε := by positivity
  have hlhs : ∀ t : ℝ, |t| ≤ ε →
      HasSum (fun k => t ^ k * laplacian (Taylor.piece P k) x) (t ^ 2 * laplacian P.sum (t • x)) :=
    fun t ht => ((hGR.laps (hmem t ht)).mul_left (t ^ 2)).congr_fun fun k =>
      (Taylor.lap_scale P k t x).symm
  have hrhs : ∀ t : ℝ, |t| ≤ ε →
      HasSum (fun k => t ^ (k + 2) * (μ * Taylor.piece P k x)) (t ^ 2 * (μ * P.sum (t • x))) :=
    fun t ht => (((hGR.values (hmem t ht)).mul_left μ).mul_left (t ^ 2)).congr_fun fun k => by
      rw [Taylor.piece_scale]; ring
  have heq_fn : ∀ t ∈ Ioo (-ε) ε, t ^ 2 * laplacian P.sum (t • x) = t ^ 2 * (μ * P.sum (t • x)) := by
    intro t ht
    rw [Taylor.lap_transfer hGR (Taylor.lap_local hP he) (hmem t (abs_lt.mpr ht).le)]
  have hshifted : ∀ t : ℝ, |t| ≤ ε →
      HasSum (fun k => t ^ k * (if 2 ≤ k then laplacian (Taylor.piece P k) x -
        μ * Taylor.piece P (k - 2) x else laplacian (Taylor.piece P k) x)) 0 := by
    intro t ht
    have h1 := hlhs t ht
    have h2 : HasSum (fun k => t ^ k * (if 2 ≤ k then μ * Taylor.piece P (k - 2) x else 0))
        (t ^ 2 * (μ * P.sum (t • x))) := by
      have hshift := (hasSum_nat_add_iff' 2).mpr (hrhs t ht)
      have hsum_eq : ∑ i ∈ Finset.range 2,
          t ^ i * (if 2 ≤ i then μ * Taylor.piece P (i - 2) x else 0) = 0 := by
        simp [Finset.sum_range_succ]
      rw [← hasSum_nat_add_iff' 2, hsum_eq, sub_zero]
      exact (hrhs t ht).congr_fun fun k => by simp
    have hsub := h1.sub h2
    have hval : t ^ 2 * laplacian P.sum (t • x) - t ^ 2 * (μ * P.sum (t • x)) = 0 := by
      by_cases hlt : |t| < ε
      · exact sub_eq_zero.mpr (heq_fn t (abs_lt.mp hlt))
      · have : t ^ 2 * laplacian P.sum (t • x) = t ^ 2 * (μ * P.sum (t • x)) := by
          rw [Taylor.lap_transfer hGR (Taylor.lap_local hP he) (hmem t ht)]
        exact sub_eq_zero.mpr this
    rw [hval] at hsub
    refine hsub.congr_fun fun k => ?_
    by_cases hk : 2 ≤ k <;> simp [hk]
    ring
  let a : ℕ → ℝ := fun k => if 2 ≤ k then laplacian (Taylor.piece P k) x -
    μ * Taylor.piece P (k - 2) x else laplacian (Taylor.piece P k) x
  have hQ : ENNReal.ofReal ε ≤ (FormalMultilinearSeries.ofScalars ℝ a).radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hε.le]
    apply (FormalMultilinearSeries.ofScalars ℝ a).le_radius_of_summable_norm
    exact (hshifted ε (abs_of_pos hε).le).summable.norm.congr fun k => by
      simp only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos hε, mul_comm, a]
      rfl
  have ha0 : a (n + 2) = 0 := by
    have hpos : 0 < (FormalMultilinearSeries.ofScalars ℝ a).radius :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε) hQ
    have hfp := (FormalMultilinearSeries.ofScalars ℝ a).hasFPowerSeriesOnBall hpos
    have heq0 : (FormalMultilinearSeries.ofScalars ℝ a).sum =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have := (hshifted t ht.le).tsum_eq
      change (FormalMultilinearSeries.ofScalars ℝ a).sum t = 0
      rw [← this]
      exact tsum_congr fun k => by
        simp only [FormalMultilinearSeries.ofScalars, a]
        by_cases hk : 2 ≤ k <;> simp [hk, mul_comm]
    have hfp0 : HasFPowerSeriesAt (fun _ : ℝ => (0 : ℝ)) (0 : FormalMultilinearSeries ℝ ℝ ℝ) 0 := by
      simpa using (hasFPowerSeriesAt_const (𝕜 := ℝ) (E := ℝ) (F := ℝ) (c := (0 : ℝ)) (e := (0 : ℝ)))
    have hser := (hfp.hasFPowerSeriesAt.congr heq0).eq_formalMultilinearSeries hfp0
    have := congrArg (fun S : FormalMultilinearSeries ℝ ℝ ℝ => S (n + 2) (fun _ => 1)) hser
    simpa [FormalMultilinearSeries.ofScalars, smul_eq_mul] using this
  simp only [a, show 2 ≤ n + 2 by omega, ↓reduceIte, Nat.add_sub_cancel] at ha0
  have hreal_l : MvPolynomial.eval x (lap (polyOfPiece P (n + 2))) = laplacian (Taylor.piece P (n + 2)) x := by
    change realize (lap (polyOfPiece P (n + 2))) x = _
    rw [← Heat.laplacian_realize]
    congr 1; funext y; exact realize_polyOfPiece P (n + 2) y
  have hreal_r : MvPolynomial.eval x (μ • polyOfPiece P n) = μ * Taylor.piece P n x := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]
    exact congrArg (μ * ·) (realize_polyOfPiece P n x)
  rw [hreal_l, hreal_r]; linarith

/-! Reverse `L²(S²) → sup(S²)` estimate via ball mean value and 3D spherical Jacobian. -/

private def sphMap (z : Fin 3 → ℝ) : Point :=
  z 0 • spherePt (z 1) (z 2)

private def sphDeriv (z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sin (z 1) * Real.cos (z 2),
     z 0 * Real.cos (z 1) * Real.cos (z 2),
     -z 0 * Real.sin (z 1) * Real.sin (z 2);
     Real.sin (z 1) * Real.sin (z 2),
     z 0 * Real.cos (z 1) * Real.sin (z 2),
     z 0 * Real.sin (z 1) * Real.cos (z 2);
     Real.cos (z 1),
     -z 0 * Real.sin (z 1),
     0]

private lemma det_sphDeriv (z : Fin 3 → ℝ) : (sphDeriv z).det = z 0 ^ 2 * Real.sin (z 1) := by
  rw [Matrix.det_fin_three]
  simp only [sphDeriv, Matrix.of_apply, Matrix.cons_val]
  have hc1 : Real.cos (z 1) ^ 2 = 1 - Real.sin (z 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (z 1)]
  have hc2 : Real.cos (z 2) ^ 2 = 1 - Real.sin (z 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (z 2)]
  ring_nf; rw [hc1, hc2]; ring

private lemma hasFDerivAt_sphMap (z : Fin 3 → ℝ) :
    HasFDerivAt sphMap (sphDeriv z).toLin'.toContinuousLinearMap z := by
  have hd_i (i : Fin 3) : HasFDerivAt (fun w : Fin 3 → ℝ => sphMap w i)
      (∑ j : Fin 3, sphDeriv z i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) z := by
    have hproj (j : Fin 3) : HasFDerivAt (fun w : Fin 3 → ℝ => w j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt
    fin_cases i
    · have h := (hproj 0).mul (((hproj 1).sin).mul ((hproj 2).cos))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun w => by simp [sphMap, spherePt])
      ext v; simp [Fin.sum_univ_three, sphDeriv]; ring
    · have h := (hproj 0).mul (((hproj 1).sin).mul ((hproj 2).sin))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun w => by simp [sphMap, spherePt])
      ext v; simp [Fin.sum_univ_three, sphDeriv]; ring
    · have h := (hproj 0).mul ((hproj 1).cos)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun w => by simp [sphMap, spherePt])
      ext v; simp [Fin.sum_univ_three, sphDeriv]; ring
  have heq_clm : (sphDeriv z).toLin'.toContinuousLinearMap =
      ContinuousLinearMap.pi fun i => ∑ j : Fin 3, sphDeriv z i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j := by
    ext v i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [heq_clm]
  exact hasFDerivAt_pi.mpr hd_i

private def sphBox (δ : ℝ) : Set (Fin 3 → ℝ) :=
  {z | z 0 ∈ Ioo 0 δ ∧ z 1 ∈ Ioo 0 Real.pi ∧ z 2 ∈ Ioo 0 (2 * Real.pi)}

private lemma sphMap_injOn (δ : ℝ) : InjOn sphMap (sphBox δ) := by
  intro a ha b hb he
  have hnorm (z : Fin 3 → ℝ) (hz : 0 < z 0) :
      sphMap z 0 ^ 2 + sphMap z 1 ^ 2 + sphMap z 2 ^ 2 = z 0 ^ 2 := by
    simp only [sphMap, Pi.smul_apply, smul_eq_mul]
    linear_combination z 0 ^ 2 * spherePt_norm_sq (z 1) (z 2)
  have h0_sq : a 0 ^ 2 = b 0 ^ 2 := by
    rw [← hnorm a ha.1.1, ← hnorm b hb.1.1, he]
  have h0 : a 0 = b 0 := by nlinarith [ha.1.1, hb.1.1]
  have hz2 : Real.cos (a 1) = Real.cos (b 1) := by
    have := congrFun he 2
    simp only [sphMap, spherePt, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, h0] at this
    exact mul_left_cancel₀ hb.1.1.ne' this
  have h1 : a 1 = b 1 :=
    Real.strictAntiOn_cos.injOn (Ioo_subset_Icc_self ha.2.1) (Ioo_subset_Icc_self hb.2.1) hz2
  have hs_pos : 0 < b 0 * Real.sin (b 1) :=
    mul_pos hb.1.1 (Real.sin_pos_of_pos_of_lt_pi hb.2.1.1 hb.2.1.2)
  have hcφ : Real.cos (a 2) = Real.cos (b 2) := by
    have := congrFun he 0
    simp only [sphMap, spherePt, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, h0, h1, ← mul_assoc] at this
    exact mul_left_cancel₀ hs_pos.ne' this
  have hsφ : Real.sin (a 2) = Real.sin (b 2) := by
    have := congrFun he 1
    simp only [sphMap, spherePt, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, h0, h1, ← mul_assoc] at this
    exact mul_left_cancel₀ hs_pos.ne' this
  have h2 : a 2 = b 2 := by
    by_cases hle : a 2 ≤ Real.pi
    · by_cases hle' : b 2 ≤ Real.pi
      · exact Real.strictAntiOn_cos.injOn ⟨ha.2.2.1.le, hle⟩ ⟨hb.2.2.1.le, hle'⟩ hcφ
      · exfalso
        have hsn_a : 0 ≤ Real.sin (a 2) := Real.sin_nonneg_of_nonneg_of_le_pi ha.2.2.1.le hle
        have hsn_b : Real.sin (b 2) < 0 := by
          have : 0 < Real.sin (b 2 - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hb.2.2.2])
          have hsh : Real.sin (b 2 - Real.pi) = -Real.sin (b 2) := by
            simpa [sub_eq_add_neg] using Real.sin_sub_pi (b 2) |> fun h => by linarith
          linarith
        linarith
    · by_cases hle' : b 2 ≤ Real.pi
      · exfalso
        have hsn_b : 0 ≤ Real.sin (b 2) := Real.sin_nonneg_of_nonneg_of_le_pi hb.2.2.1.le hle'
        have hsn_a : Real.sin (a 2) < 0 := by
          have : 0 < Real.sin (a 2 - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.2.2.2])
          have hsh := Real.sin_sub_pi (a 2); linarith
        linarith
      · have heq := Real.strictAntiOn_cos.injOn
          ⟨by linarith [ha.2.2.2], by linarith⟩ ⟨by linarith [hb.2.2.2], by linarith⟩
          (show Real.cos (2 * Real.pi - a 2) = Real.cos (2 * Real.pi - b 2) by
            rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcφ])
        linarith
  funext i; fin_cases i <;> assumption

private lemma measurableSet_sphBox (δ : ℝ) : MeasurableSet (sphBox δ) :=
  (measurable_pi_apply 0 measurableSet_Ioo).inter
    ((measurable_pi_apply 1 measurableSet_Ioo).inter (measurable_pi_apply 2 measurableSet_Ioo))

private lemma sphBox_eq_pi (δ : ℝ) :
    sphBox δ = Set.univ.pi ![Ioo 0 δ, Ioo 0 Real.pi, Ioo 0 (2 * Real.pi)] := by
  ext z; constructor
  · rintro ⟨h0, h1, h2⟩ i _
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h; exact ⟨h 0 trivial, h 1 trivial, h 2 trivial⟩

private lemma integral_sphBox_iter {δ : ℝ} (hδ : 0 ≤ δ) {g : ℝ → ℝ → ℝ → ℝ}
    (hg : Continuous (fun z : ℝ × ℝ × ℝ => g z.1 z.2.1 z.2.2)) :
    ∫ z in sphBox δ, g (z 0) (z 1) (z 2) =
      ∫ ρ in (0 : ℝ)..δ, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g ρ θ φ := by
  let e : (ℝ × ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun z => (z 0, z 1, z 2)
      left_inv := fun _ => by simp
      right_inv := fun z => by funext i; fin_cases i <;> simp
      measurable_toFun := Measurable.of_eval fun i => by
        fin_cases i
        · exact measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd
      measurable_invFun := (measurable_pi_apply 0).prodMk
        ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)) }
  have hmp : MeasurePreserving e
      (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume))
      MeasureTheory.volume := by
    have hcomp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.comp
      ((MeasurePreserving.id MeasureTheory.volume).prod
        (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm)
    have hfun : (⇑(Fin.consEquiv fun _ : Fin 3 => ℝ) ∘ Prod.map id fun p : ℝ × ℝ => ![p.1, p.2]) = ⇑e := by
      funext p i; fin_cases i <;> rfl
    have hvol : (MeasureTheory.volume : Measure (ℝ × (ℝ × ℝ))) =
        MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume) := rfl
    convert hcomp using 1
    funext p i; fin_cases i <;> rfl
  have hset : e ⁻¹' sphBox δ = Ioo 0 δ ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)) := by
    ext p; simp [e, sphBox]
  have hi_prod : IntegrableOn (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)
      (Ioo 0 δ ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)))
      (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume)) := by
    have hsub : Ioo 0 δ ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)) ⊆
        Icc 0 δ ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)) :=
      Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    exact (hg.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set hsub
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding _ (sphBox δ), hset]
  change ∫ p in Ioo 0 δ ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)), g p.1 p.2.1 p.2.2
    ∂(MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume)) = _
  rw [MeasureTheory.setIntegral_prod _ hi_prod]
  rw [intervalIntegral.integral_of_le hδ,
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
  have hi_inner : IntegrableOn (fun q : ℝ × ℝ => g ρ q.1 q.2)
      (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)) (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hsub := Set.prod_mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := Real.pi))
      (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 2 * Real.pi))
    exact (((hg.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  rw [MeasureTheory.setIntegral_prod _ hi_inner]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

private lemma integral_ball_sph_le {δ : ℝ} (hδ : 0 < δ) (x : Point) {f : Point → ℝ}
    (hf : Continuous f) (hnn : ∀ z, 0 ≤ f z)
    (hsub : ball x δ ⊆ ball 0 1) :
    ∫ ρ in (0 : ℝ)..δ, ρ ^ 2 * sphereInt (fun ω => f (x + ρ • ω)) ≤
      ∫ ρ in (0 : ℝ)..1, ρ ^ 2 * sphereInt (fun ω => f (ρ • ω)) := by
  have hjac (R : ℝ) (hR : 0 < R) (y : Point) :
      ∫ ρ in (0 : ℝ)..R, ρ ^ 2 * sphereInt (fun ω => f (y + ρ • ω)) =
        ∫ z in sphMap '' sphBox R, f (y + z) := by
    have hch := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume
      (measurableSet_sphBox R) (fun z _ => (hasFDerivAt_sphMap z).hasFDerivWithinAt)
      (sphMap_injOn R) (fun z => f (y + z))
    rw [hch]
    have heq : EqOn (fun z : Fin 3 → ℝ => |(sphDeriv z).det| • f (y + sphMap z))
        (fun z : Fin 3 → ℝ => z 0 ^ 2 * Real.sin (z 1) * f (y + z 0 • spherePt (z 1) (z 2)))
        (sphBox R) := fun z hz => by
      simp only [smul_eq_mul, det_sphDeriv, abs_mul, abs_of_nonneg (sq_nonneg (z 0)),
        abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hz.2.1.1 hz.2.1.2), sphMap]
    have hdet_eq : ∫ z in sphBox R,
        |((sphDeriv z).toLin'.toContinuousLinearMap).det| • f (y + sphMap z) =
        ∫ z in sphBox R, z 0 ^ 2 * Real.sin (z 1) * f (y + z 0 • spherePt (z 1) (z 2)) := by
      refine setIntegral_congr_fun (measurableSet_sphBox R) fun z hz => ?_
      have hld : LinearMap.det (sphDeriv z).toLin' = (sphDeriv z).det := by
        rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))]
        congr 1; ext i j
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      change |LinearMap.det (sphDeriv z).toLin'| • f (y + sphMap z) = _
      rw [hld]; exact heq hz
    rw [hdet_eq]
    rw [integral_sphBox_iter hR.le (g := fun ρ θ φ => ρ ^ 2 * Real.sin θ * f (y + ρ • spherePt θ φ))
      (((continuous_fst.pow 2).mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).mul
        (hf.comp (continuous_const.add (continuous_fst.smul (continuous_spherePt.comp continuous_snd)))))]
    refine intervalIntegral.integral_congr fun ρ _ => ?_
    unfold sphereInt
    simp_rw [show ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ρ ^ 2 * Real.sin θ * f (y + ρ • spherePt θ φ)) =
        ρ ^ 2 * ((∫ φ in (0 : ℝ)..(2 * Real.pi), f (y + ρ • spherePt θ φ)) * Real.sin θ) from
      fun θ => by rw [intervalIntegral.integral_const_mul]; ring]
    exact (intervalIntegral.integral_const_mul (ρ ^ 2) _).symm
  have h1 := hjac δ hδ x
  have h2 := hjac 1 one_pos 0
  simp only [zero_add] at h2
  rw [h1, h2]
  have htrans : ∫ z in sphMap '' sphBox δ, f (x + z) =
      ∫ z in (x + ·) '' (sphMap '' sphBox δ), f z :=
    ((measurePreserving_add_left MeasureTheory.volume x).setIntegral_image_emb
      (measurableEmbedding_addLeft x) f _).symm
  rw [htrans]
  have hsub1 : (x + ·) '' (sphMap '' sphBox δ) ⊆ ball x δ := by
    rintro _ ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨hδ, ?_⟩
    simp only [Set.mem_ofPred_eq, sphMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    have hnsq : (z 0 * spherePt (z 1) (z 2) 0) ^ 2 + (z 0 * spherePt (z 1) (z 2) 1) ^ 2 +
        (z 0 * spherePt (z 1) (z 2) 2) ^ 2 = z 0 ^ 2 := by
      linear_combination z 0 ^ 2 * spherePt_norm_sq (z 1) (z 2)
    rw [hnsq]; nlinarith [hz.1.1, hz.1.2]
  have hnull : MeasureTheory.volume (ball 0 1 \ (sphMap '' sphBox 1)) = 0 := by
    refine measure_mono_null (t := {p : Point | p 1 = 0}) (fun p ⟨hp1, hp2⟩ => ?_) ?_
    · by_contra hy
      have hρ2 : 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
        nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (p 0), sq_nonneg (p 2)]
      have hρ_pos : 0 < √(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := Real.sqrt_pos.mpr hρ2
      have hρ_lt : √(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) < 1 :=
        (Real.sqrt_lt' one_pos).mpr (by simpa [ball, dot₃, sq] using hp1.2)
      let ρ := √(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
      have hρ_sq : ρ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := Real.sq_sqrt hρ2.le
      have hxy : 0 < p 0 ^ 2 + p 1 ^ 2 := by
        nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (p 0)]
      let θ := Real.arccos (p 2 / ρ)
      have hcos_lt : -1 < p 2 / ρ ∧ p 2 / ρ < 1 :=
        ⟨(lt_div_iff₀ hρ_pos).mpr (by nlinarith), (div_lt_iff₀ hρ_pos).mpr (by nlinarith)⟩
      have hθ : θ ∈ Ioo 0 Real.pi :=
        ⟨Real.arccos_pos.mpr hcos_lt.2, Real.arccos_lt_pi.mpr hcos_lt.1⟩
      have hsinθ : Real.sin θ = √(p 0 ^ 2 + p 1 ^ 2) / ρ := by
        rw [Real.sin_arccos]
        have : 1 - (p 2 / ρ) ^ 2 = (p 0 ^ 2 + p 1 ^ 2) / ρ ^ 2 := by
          have hden : p 2 ^ 2 + p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by linarith
          field_simp [hρ_pos.ne']; rw [hρ_sq]; field_simp [hden]; ring
        rw [this, Real.sqrt_div hxy.le, Real.sqrt_sq hρ_pos.le]
      let φ := if 0 < p 1 then Real.arccos (p 0 / √(p 0 ^ 2 + p 1 ^ 2))
               else 2 * Real.pi - Real.arccos (p 0 / √(p 0 ^ 2 + p 1 ^ 2))
      have hrxy_pos : 0 < √(p 0 ^ 2 + p 1 ^ 2) := Real.sqrt_pos.mpr hxy
      have hrxy_sq : √(p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt hxy.le
      have hcxy : -1 < p 0 / √(p 0 ^ 2 + p 1 ^ 2) ∧ p 0 / √(p 0 ^ 2 + p 1 ^ 2) < 1 := by
        have hlt_sq : p 0 ^ 2 < √(p 0 ^ 2 + p 1 ^ 2) ^ 2 := by
          rw [hrxy_sq]; nlinarith [sq_pos_of_ne_zero hy]
        have habs : |p 0| < √(p 0 ^ 2 + p 1 ^ 2) := by
          simpa [abs_of_pos hrxy_pos] using sq_lt_sq.mp hlt_sq
        have hpm := abs_lt.mp habs
        exact ⟨(lt_div_iff₀ hrxy_pos).mpr (by linarith), (div_lt_iff₀ hrxy_pos).mpr (by linarith)⟩
      have hφ : φ ∈ Ioo 0 (2 * Real.pi) := by
        unfold φ; split_ifs
        · exact ⟨Real.arccos_pos.mpr hcxy.2,
            (Real.arccos_lt_pi.mpr hcxy.1).trans (by linarith [Real.pi_pos])⟩
        · exact ⟨by linarith [Real.arccos_lt_pi.mpr hcxy.1, Real.pi_pos],
            by linarith [Real.arccos_pos.mpr hcxy.2]⟩
      have hcosφ : Real.cos φ = p 0 / √(p 0 ^ 2 + p 1 ^ 2) := by
        unfold φ; split_ifs
        · exact Real.cos_arccos hcxy.1.le hcxy.2.le
        · rw [Real.cos_two_pi_sub, Real.cos_arccos hcxy.1.le hcxy.2.le]
      have hsinφ : Real.sin φ = p 1 / √(p 0 ^ 2 + p 1 ^ 2) := by
        have hrt : √(1 - (p 0 / √(p 0 ^ 2 + p 1 ^ 2)) ^ 2) = |p 1| / √(p 0 ^ 2 + p 1 ^ 2) := by
          have : 1 - (p 0 / √(p 0 ^ 2 + p 1 ^ 2)) ^ 2 = (p 1 / √(p 0 ^ 2 + p 1 ^ 2)) ^ 2 := by
            field_simp [hrxy_pos.ne']; linarith
          rw [this, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hrxy_pos]
        unfold φ; split_ifs with hp1
        · rw [Real.sin_arccos, hrt, abs_of_pos hp1]
        · rw [Real.sin_two_pi_sub, Real.sin_arccos, hrt,
            abs_of_neg (lt_of_le_of_ne (le_of_not_gt hp1) hy)]; ring
      apply hp2
      refine ⟨![ρ, θ, φ], ⟨⟨hρ_pos, hρ_lt⟩, hθ, hφ⟩, ?_⟩
      funext i; fin_cases i
      · change ρ * (Real.sin θ * Real.cos φ) = p 0
        rw [hsinθ, hcosφ]; field_simp [hρ_pos.ne', hrxy_pos.ne']; exact mul_div_cancel_left₀ (p 0) hρ_pos.ne'
      · change ρ * (Real.sin θ * Real.sin φ) = p 1
        rw [hsinθ, hsinφ]; field_simp [hρ_pos.ne', hrxy_pos.ne']; exact mul_div_cancel_left₀ (p 1) hρ_pos.ne'
      · change ρ * Real.cos θ = p 2
        rw [show Real.cos θ = p 2 / ρ from Real.cos_arccos hcos_lt.1.le hcos_lt.2.le]
        exact mul_div_cancel₀ (p 2) hρ_pos.ne'
    · have := MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume
        (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1))
        (by intro he; have : (1 : ℝ) = 0 := by
              have hmem : (![0, 1, 0] : Point) ∈ (⊤ : Submodule ℝ Point) := Submodule.mem_top
              rw [← he] at hmem; simp at hmem
            norm_num at this)
      exact this
  have hsub2 : sphMap '' sphBox 1 ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨by change (0 : ℝ) < 1; norm_num, ?_⟩
    simp only [Set.mem_ofPred_eq, sphMap, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero]
    have hnsq : (z 0 * spherePt (z 1) (z 2) 0) ^ 2 + (z 0 * spherePt (z 1) (z 2) 1) ^ 2 +
        (z 0 * spherePt (z 1) (z 2) 2) ^ 2 = z 0 ^ 2 := by
      linear_combination z 0 ^ 2 * spherePt_norm_sq (z 1) (z 2)
    rw [hnsq]; nlinarith [hz.1.1, hz.1.2]
  have hint1 : IntegrableOn f (ball 0 1) MeasureTheory.volume := by
    refine (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ?_
    intro p hp; rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs]
    have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 < 1 := by simpa [ball, dot₃, sq] using hp.2
    have h0 : p 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have h1 : p 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 2)]
    have h2 : p 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hi : p i ^ 2 ≤ 1 := by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    exact le_of_sq_le_sq (by simpa [sq_abs] using hi) zero_le_one
  have heq_b1 : ∫ z in sphMap '' sphBox 1, f z = ∫ z in ball 0 1, f z :=
    MeasureTheory.setIntegral_congr_set (ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hsub2], hnull⟩)
  rw [heq_b1]
  exact MeasureTheory.setIntegral_mono_set hint1 (Eventually.of_forall hnn)
    (Eventually.of_forall fun z hz => hsub (hsub1 hz))

/-- Elementary polynomial reverse norm bound on `S²`:
`sup_{S²} |h| ≤ e * (l + 1)² * ‖h‖_{L²(S²)}` for every homogeneous harmonic polynomial of degree `l`. -/
theorem sup_le_l2Norm {l : ℕ} {h : Poly} (hh : h.IsHomogeneous l) (hlap : lap h = 0)
    {y : Point} (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1) :
    |realize h y| ≤ Real.exp 1 * ((l : ℝ) + 1) ^ 2 * l2Norm (realize h) := by
  let δ : ℝ := 1 / ((l : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let x : Point := ((l : ℝ) / ((l : ℝ) + 1)) • y
  have hsub : ball x δ ⊆ ball 0 1 := by
    intro z hz
    refine ⟨by change (0 : ℝ) < 1; norm_num, ?_⟩
    have hd : (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 + (z 2 - x 2) ^ 2 < δ ^ 2 := by
      simpa [ball, dot₃, sq] using hz.2
    let a := √((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 + (z 2 - x 2) ^ 2)
    have ha : a < δ := (Real.sqrt_lt' hδ).mpr hd
    have hxn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ((l : ℝ) / ((l : ℝ) + 1)) ^ 2 := by
      simp only [x, Pi.smul_apply, smul_eq_mul]
      linear_combination ((l : ℝ) / ((l : ℝ) + 1)) ^ 2 * hy
    have hcs : ((z 0 - x 0) * x 0 + (z 1 - x 1) * x 1 + (z 2 - x 2) * x 2) ^ 2 ≤
        a ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg ((z 0 - x 0) * x 1 - (z 1 - x 1) * x 0),
        sq_nonneg ((z 0 - x 0) * x 2 - (z 2 - x 2) * x 0),
        sq_nonneg ((z 1 - x 1) * x 2 - (z 2 - x 2) * x 1)]
    have hdot : (z 0 - x 0) * x 0 + (z 1 - x 1) * x 1 + (z 2 - x 2) * x 2 ≤
        a * ((l : ℝ) / ((l : ℝ) + 1)) := by
      have hr : 0 ≤ a * ((l : ℝ) / ((l : ℝ) + 1)) := by positivity
      exact le_of_sq_le_sq (show ((z 0 - x 0) * x 0 + (z 1 - x 1) * x 1 + (z 2 - x 2) * x 2) ^ 2 ≤
          (a * ((l : ℝ) / ((l : ℝ) + 1))) ^ 2 by rw [mul_pow, ← hxn]; exact hcs) hr
    have hzsq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 =
        ((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 + (z 2 - x 2) ^ 2) +
        2 * ((z 0 - x 0) * x 0 + (z 1 - x 1) * x 1 + (z 2 - x 2) * x 2) +
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by ring
    change (z 0 - 0) ^ 2 + (z 1 - 0) ^ 2 + (z 2 - 0) ^ 2 < 1 ^ 2
    simp only [sub_zero, one_pow]
    have ha_sq : a ^ 2 = (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 + (z 2 - x 2) ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [hzsq, hxn, ← ha_sq]
    have hsum : a + (l : ℝ) / ((l : ℝ) + 1) < 1 := by
      have : δ + (l : ℝ) / ((l : ℝ) + 1) = 1 := by unfold δ; field_simp; ring
      linarith
    have hnn_sum : 0 ≤ a + (l : ℝ) / ((l : ℝ) + 1) := by positivity
    nlinarith
  -- Solid mean value via `harm_mean_value` + Cauchy–Schwarz
  have hmv_int : (4 * Real.pi * δ ^ 3 / 3) * realize h x =
      ∫ ρ in (0 : ℝ)..δ, ρ ^ 2 * sphereInt (fun ω => realize h (x + ρ • ω)) := by
    have heq : (fun ρ : ℝ => ρ ^ 2 * sphereInt (fun ω => realize h (x + ρ • ω))) =
        fun ρ => ρ ^ 2 * (4 * Real.pi * realize h x) := by
      funext ρ; rw [harm_mean_value hlap x ρ]
    rw [heq, intervalIntegral.integral_mul_const, integral_pow]; ring
  have hcs_ball : ((4 * Real.pi * δ ^ 3 / 3) * realize h x) ^ 2 ≤
      (4 * Real.pi * δ ^ 3 / 3) *
        ∫ ρ in (0 : ℝ)..δ, ρ ^ 2 * sphereInt (fun ω => realize h (x + ρ • ω) ^ 2) := by
    rw [hmv_int]
    let w : ℝ → ℝ := fun ρ => ρ ^ 2 * sphereInt (fun ω => realize h (x + ρ • ω))
    let q : ℝ → ℝ := fun ρ => ρ ^ 2 * sphereInt (fun ω => realize h (x + ρ • ω) ^ 2)
    have hc_s (k : Point → ℝ) (hk : Continuous k) : Continuous (fun ρ => sphereInt (fun w => k (x + ρ • w))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun ρ θ => (∫ φ in (0 : ℝ)..(2 * Real.pi), k (x + ρ • spherePt θ φ)) * Real.sin θ)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (z : ℝ × ℝ) φ => k (x + z.1 • spherePt z.2 φ))
          (hk.comp (continuous_const.add ((continuous_fst.comp continuous_fst).smul
            (continuous_spherePt.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))) _ _).mul
          (Real.continuous_sin.comp continuous_snd)) _ _
    have hpt (ρ : ℝ) : sphereInt (fun ω => realize h (x + ρ • ω)) ^ 2 ≤
        (4 * Real.pi) * sphereInt (fun ω => realize h (x + ρ • ω) ^ 2) := by
      have hsc_c : Continuous (fun w : Point => x + ρ • w) :=
        continuous_const.add (continuous_const_smul ρ)
      have := sphereInt_cauchy_schwarz (f := fun _ => (1 : ℝ))
        (g := fun ω => realize h (x + ρ • ω)) continuous_const
        ((cont_realize h).comp hsc_c)
      simpa [l2Sq, sphereInt_const] using this
    by_contra hlt; push Not at hlt
    have hnn (t : ℝ) : 0 ≤ (4 * Real.pi * δ ^ 3 / 3) * t ^ 2 + 2 * (∫ ρ in (0 : ℝ)..δ, w ρ) * t +
        (∫ ρ in (0 : ℝ)..δ, q ρ) := by
      have hi : 0 ≤ ∫ ρ in (0 : ℝ)..δ, ρ ^ 2 * sphereInt (fun ω => (t + realize h (x + ρ • ω)) ^ 2) := by
        refine intervalIntegral.integral_nonneg hδ.le fun ρ _ => ?_
        exact mul_nonneg (sq_nonneg ρ) (sphereInt_nonneg fun _ _ => sq_nonneg _)
      have hlin : ∫ ρ in (0 : ℝ)..δ, ρ ^ 2 * sphereInt (fun ω => (t + realize h (x + ρ • ω)) ^ 2) =
          (4 * Real.pi * δ ^ 3 / 3) * t ^ 2 + 2 * (∫ ρ in (0 : ℝ)..δ, w ρ) * t +
          (∫ ρ in (0 : ℝ)..δ, q ρ) := by
        have hexp (ρ : ℝ) : ρ ^ 2 * sphereInt (fun ω => (t + realize h (x + ρ • ω)) ^ 2) =
            (4 * Real.pi * t ^ 2) * ρ ^ 2 + (2 * t) * w ρ + q ρ := by
          have hc1 : Continuous (fun ω => realize h (x + ρ • ω)) :=
            (cont_realize h).comp (continuous_const.add (continuous_const_smul ρ))
          have hsq : sphereInt (fun ω => (t + realize h (x + ρ • ω)) ^ 2) =
              sphereInt (fun _ => t ^ 2) + sphereInt (fun ω => (2 * t) * realize h (x + ρ • ω)) +
              sphereInt (fun ω => realize h (x + ρ • ω) ^ 2) := by
            have he : (fun ω => (t + realize h (x + ρ • ω)) ^ 2) =
                fun ω => (t ^ 2 + (2 * t) * realize h (x + ρ • ω)) + realize h (x + ρ • ω) ^ 2 := by
              funext ω; ring
            rw [he, sphereInt_add (f := fun ω => t ^ 2 + (2 * t) * realize h (x + ρ • ω))
                (g := fun ω => realize h (x + ρ • ω) ^ 2)
                (continuous_const.add (continuous_const.mul hc1)) (hc1.pow 2),
              sphereInt_add (f := fun _ => t ^ 2) (g := fun ω => (2 * t) * realize h (x + ρ • ω))
                continuous_const (continuous_const.mul hc1)]
          rw [hsq, sphereInt_const, sphereInt_const_mul]; dsimp only [w, q]; ring
        simp_rw [hexp]
        have hi1 : IntervalIntegrable (fun ρ => (4 * Real.pi * t ^ 2) * ρ ^ 2) MeasureTheory.volume 0 δ :=
          (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun ρ => (2 * t) * w ρ) MeasureTheory.volume 0 δ :=
          (continuous_const.mul ((continuous_pow 2).mul (hc_s _ (cont_realize h)))).intervalIntegrable _ _
        have hi3 : IntervalIntegrable q MeasureTheory.volume 0 δ :=
          ((continuous_pow 2).mul (hc_s _ ((cont_realize h).pow 2))).intervalIntegrable _ _
        rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
        ring
      linarith
    have hV : 0 < 4 * Real.pi * δ ^ 3 / 3 := by positivity
    have := hnn (-(∫ ρ in (0 : ℝ)..δ, w ρ) / (4 * Real.pi * δ ^ 3 / 3))
    have hc : (4 * Real.pi * δ ^ 3 / 3) * (-(∫ ρ in (0 : ℝ)..δ, w ρ) / (4 * Real.pi * δ ^ 3 / 3)) ^ 2 +
        2 * (∫ ρ in (0 : ℝ)..δ, w ρ) * (-(∫ ρ in (0 : ℝ)..δ, w ρ) / (4 * Real.pi * δ ^ 3 / 3)) +
        (∫ ρ in (0 : ℝ)..δ, q ρ) =
        ((4 * Real.pi * δ ^ 3 / 3) * (∫ ρ in (0 : ℝ)..δ, q ρ) - (∫ ρ in (0 : ℝ)..δ, w ρ) ^ 2) /
          (4 * Real.pi * δ ^ 3 / 3) := by
      field_simp [hV.ne']; ring
    rw [hc] at this
    have := (div_nonneg_iff.mp this).resolve_right (fun hm => by linarith)
    linarith
  have hmono := integral_ball_sph_le hδ x (f := fun z => realize h z ^ 2)
    ((cont_realize h).pow 2) (fun _ => sq_nonneg _) hsub
  have hunit : ∫ ρ in (0 : ℝ)..1, ρ ^ 2 * sphereInt (fun ω => realize h (ρ • ω) ^ 2) =
      l2Sq (realize h) / (2 * (l : ℝ) + 3) := by
    have heq : (fun ρ : ℝ => ρ ^ 2 * sphereInt (fun ω => realize h (ρ • ω) ^ 2)) =
        fun ρ => ρ ^ (2 * l + 2) * l2Sq (realize h) := by
      funext ρ
      have hsc : (fun w => realize h (ρ • w) ^ 2) = fun w => (ρ ^ (2 * l)) * (realize h w ^ 2) := by
        funext w
        have hev : MvPolynomial.eval (ρ • w) h = ρ ^ l • MvPolynomial.eval w h := hh.eval_smul ρ w
        change (MvPolynomial.eval (ρ • w) h) ^ 2 = _
        rw [hev, smul_eq_mul, mul_pow, ← pow_mul, mul_comm l 2]
        rfl
      rw [hsc, sphereInt_const_mul]; unfold l2Sq
      rw [show 2 * l + 2 = 2 + 2 * l by omega, pow_add]; ring
    rw [heq, intervalIntegral.integral_mul_const, integral_pow]
    have hden : ((2 * l + 2 : ℕ) : ℝ) + 1 = 2 * (l : ℝ) + 3 := by push_cast; ring
    rw [hden]; simp; ring
  have hV : 0 < 4 * Real.pi * δ ^ 3 / 3 := by positivity
  have hsq_x : realize h x ^ 2 ≤ ((l : ℝ) + 1) ^ 4 * l2Sq (realize h) := by
    have h1 : (4 * Real.pi * δ ^ 3 / 3) * realize h x ^ 2 ≤ l2Sq (realize h) / (2 * (l : ℝ) + 3) := by
      have h2 := hcs_ball.trans (mul_le_mul_of_nonneg_left (hmono.trans_eq hunit) hV.le)
      have : (4 * Real.pi * δ ^ 3 / 3) * ((4 * Real.pi * δ ^ 3 / 3) * realize h x ^ 2) =
          ((4 * Real.pi * δ ^ 3 / 3) * realize h x) ^ 2 := by ring
      rw [← this] at h2
      exact le_of_mul_le_mul_left h2 hV
    have h2 : realize h x ^ 2 ≤ 3 / (4 * Real.pi * (2 * (l : ℝ) + 3)) * ((l : ℝ) + 1) ^ 3 *
        l2Sq (realize h) := by
      have hVinv : (3 / (4 * Real.pi * δ ^ 3)) * (4 * Real.pi * δ ^ 3 / 3) = 1 := by
        field_simp [hV.ne', Real.pi_pos.ne', hδ.ne']
      calc
        realize h x ^ 2 = (3 / (4 * Real.pi * δ ^ 3)) * ((4 * Real.pi * δ ^ 3 / 3) * realize h x ^ 2) := by
          rw [← mul_assoc, hVinv, one_mul]
        _ ≤ (3 / (4 * Real.pi * δ ^ 3)) * (l2Sq (realize h) / (2 * (l : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 3 / (4 * Real.pi * (2 * (l : ℝ) + 3)) * ((l : ℝ) + 1) ^ 3 * l2Sq (realize h) := by
          unfold δ; field_simp [Real.pi_pos.ne']
    have hfac1 : 3 / (4 * Real.pi * (2 * (l : ℝ) + 3)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := Real.pi_gt_three
      have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      nlinarith
    have hfac2 : ((l : ℝ) + 1) ^ 3 ≤ ((l : ℝ) + 1) ^ 4 := by
      have h1l : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
      have hpow : ((l : ℝ) + 1) ^ 3 * 1 ≤ ((l : ℝ) + 1) ^ 3 * ((l : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left h1l (by positivity)
      simpa [pow_succ] using hpow
    calc
      realize h x ^ 2 ≤ 1 * ((l : ℝ) + 1) ^ 4 * l2Sq (realize h) :=
        h2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul hfac1 hfac2 (by positivity) zero_le_one) (l2Sq_nonneg _))
      _ = ((l : ℝ) + 1) ^ 4 * l2Sq (realize h) := by ring
  have habs_x : |realize h x| ≤ ((l : ℝ) + 1) ^ 2 * l2Norm (realize h) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (l2Norm_nonneg _))
    rw [sq_abs, mul_pow, show l2Norm (realize h) ^ 2 = l2Sq (realize h) from Real.sq_sqrt (l2Sq_nonneg _)]
    have heq4 : (((l : ℝ) + 1) ^ 2) ^ 2 = ((l : ℝ) + 1) ^ 4 := by ring
    rwa [heq4]
  have hsc : realize h x = ((l : ℝ) / ((l : ℝ) + 1)) ^ l * realize h y := by
    simpa [x, realize, smul_eq_mul] using hh.eval_smul ((l : ℝ) / ((l : ℝ) + 1)) y
  have hratio : Real.exp (-1) ≤ ((l : ℝ) / ((l : ℝ) + 1)) ^ l := by
    cases l with
    | zero =>
      simp only [pow_zero]
      exact Real.exp_le_one_iff.mpr (by norm_num)
    | succ l =>
      have hl_pos : (0 : ℝ) < (l + 1 : ℕ) := by positivity
      have h1 : (1 + 1 / ((l + 1 : ℕ) : ℝ)) ^ (l + 1) ≤ Real.exp 1 := by
        calc
          (1 + 1 / ((l + 1 : ℕ) : ℝ)) ^ (l + 1)
              ≤ (Real.exp (1 / ((l + 1 : ℕ) : ℝ))) ^ (l + 1) :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((l + 1 : ℕ) : ℝ))]) _
          _ = Real.exp (((l + 1 : ℕ) : ℝ) * (1 / ((l + 1 : ℕ) : ℝ))) := (Real.exp_natCast_mul _ _).symm
          _ = Real.exp 1 := by congr 1; field_simp [hl_pos.ne']
      have hinv : (1 + 1 / ((l + 1 : ℕ) : ℝ)) = (((l + 1 : ℕ) : ℝ) + 1) / ((l + 1 : ℕ) : ℝ) := by
        field_simp [hl_pos.ne']
      rw [hinv] at h1
      have hpos : (0 : ℝ) < ((((l + 1 : ℕ) : ℝ) + 1) / ((l + 1 : ℕ) : ℝ)) ^ (l + 1) := by positivity
      rw [Real.exp_neg]
      have h2 := inv_anti₀ hpos h1
      rwa [← inv_pow, inv_div] at h2
  have hmul : Real.exp (-1) * |realize h y| ≤ ((l : ℝ) + 1) ^ 2 * l2Norm (realize h) := by
    have heq : |realize h x| = ((l : ℝ) / ((l : ℝ) + 1)) ^ l * |realize h y| := by
      rw [hsc, abs_mul, abs_of_nonneg (by positivity)]
    calc
      Real.exp (-1) * |realize h y| ≤ ((l : ℝ) / ((l : ℝ) + 1)) ^ l * |realize h y| :=
        mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
      _ = |realize h x| := heq.symm
      _ ≤ ((l : ℝ) + 1) ^ 2 * l2Norm (realize h) := habs_x
  calc
    |realize h y| = Real.exp 1 * (Real.exp (-1) * |realize h y|) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp 1 * (((l : ℝ) + 1) ^ 2 * l2Norm (realize h)) :=
      mul_le_mul_of_nonneg_left hmul (Real.exp_pos 1).le
    _ = Real.exp 1 * ((l : ℝ) + 1) ^ 2 * l2Norm (realize h) := by ring

/-! Main equivalence: analytic continuation to `ball 0 R` iff `limsup_l ‖H_l‖_{L²(S²)}^{1/l} ≤ 1/R`. -/

/-- The `limsup_l ‖H_l‖_{L²(S²)}^{1/l} ≤ 1/R` growth condition (in `ℝ≥0∞`). -/
def LimsupGrowth (H : ℕ → Poly) (R : ℝ) : Prop :=
  Filter.limsup (fun l : ℕ => ENNReal.ofReal (l2Norm (realize (H l)) ^ (1 / (l : ℝ)))) atTop ≤
    (ENNReal.ofReal R)⁻¹

/-- Equivalence between `Taylor.Growth P R` and `LimsupGrowth H R` for a Helmholtz jet. -/
theorem growth_iff_limsup {P : Taylor.Jets} {H : ℕ → Poly} {μ R : ℝ} (hR : 0 < R)
    (hH : ∀ l, (H l).IsHomogeneous l ∧ lap (H l) = 0)
    (hP : ∀ n, polyOfPiece P n = helmPoly μ H n) :
    Taylor.Growth P R ↔ LimsupGrowth H R := by
  have hcont (p : Poly) : Continuous (realize p) := cont_realize p
  constructor
  · -- (⇒) `Growth P R` ⇒ `LimsupGrowth H R` via `L²(S²)` orthogonality!
    intro hG
    have hle_inv : ∀ r ∈ Ioo 0 R,
        Filter.limsup (fun l : ℕ => ENNReal.ofReal (l2Norm (realize (H l)) ^ (1 / (l : ℝ)))) atTop ≤
          (ENNReal.ofReal r)⁻¹ := by
      intro r hr
      obtain ⟨M, hM, hb⟩ := hG r hr
      obtain ⟨s, hs, hsr⟩ := exists_between hr.1
      -- Actually bound `l2Norm (H n) ≤ √(4π) * M / s ^ n` for any `s ∈ (0, r)`!
      have hbd (s : ℝ) (hs : s ∈ Ioo 0 r) :
          Filter.limsup (fun l : ℕ => ENNReal.ofReal (l2Norm (realize (H l)) ^ (1 / (l : ℝ)))) atTop ≤
            (ENNReal.ofReal s)⁻¹ := by
        have hnorm_n (n : ℕ) : l2Norm (realize (H n)) ≤ √(4 * Real.pi) * M / s ^ n := by
          -- Project `polyOfPiece P n = H n + ∑_{j≥1} coeffB * r2^j * H_{n-2j}` onto `H n` on `S²`:
          have horth : sphereInt (fun x => realize (polyOfPiece P n) x * realize (H n) x) =
              l2Sq (realize (H n)) := by
            have hpt (θ φ : ℝ) :
                realize (polyOfPiece P n) (spherePt θ φ) * realize (H n) (spherePt θ φ) =
                  ∑ j ∈ Finset.range (n / 2 + 1),
                    coeffB (n - 2 * j) μ j *
                      (realize (H (n - 2 * j)) (spherePt θ φ) * realize (H n) (spherePt θ φ)) := by
              rw [hP n]; unfold helmPoly realize
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C, map_mul, map_pow,
                show MvPolynomial.eval (spherePt θ φ) r2 = 1 from spherePt_realize_r2 θ φ,
                one_pow, one_mul]
              ring
            unfold sphereInt
            have hii_sum (s : Finset ℕ) (a b : ℝ) (f : ℕ → ℝ → ℝ)
                (hf : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b) :
                ∫ t in a..b, ∑ j ∈ s, f j t = ∑ j ∈ s, ∫ t in a..b, f j t := by
              have hfin (t : Finset ℕ) (ht : ∀ j ∈ t, IntervalIntegrable (f j) MeasureTheory.volume a b) :
                  IntervalIntegrable (fun x => ∑ j ∈ t, f j x) MeasureTheory.volume a b := by
                induction t using Finset.induction with
                | empty => simp [intervalIntegrable_const]
                | insert m u hm ihu =>
                  have he : (fun x => ∑ j ∈ insert m u, f j x) = fun x => f m x + ∑ j ∈ u, f j x := by
                    funext x; exact Finset.sum_insert hm
                  rw [he]
                  exact (ht m (Finset.mem_insert_self m u)).add
                    (ihu fun j hj => ht j (Finset.mem_insert_of_mem hj))
              induction s using Finset.induction with
              | empty => simp
              | insert k s hk ih =>
                simp_rw [Finset.sum_insert hk]
                rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
                    (hfin s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
                  ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]
            have hlin : (fun θ => (∫ φ in (0 : ℝ)..(2 * Real.pi),
                realize (polyOfPiece P n) (spherePt θ φ) * realize (H n) (spherePt θ φ)) * Real.sin θ) =
                fun θ => ∑ j ∈ Finset.range (n / 2 + 1), coeffB (n - 2 * j) μ j *
                  ((∫ φ in (0 : ℝ)..(2 * Real.pi),
                    realize (H (n - 2 * j)) (spherePt θ φ) * realize (H n) (spherePt θ φ)) * Real.sin θ) := by
              funext θ
              simp_rw [hpt θ]
              rw [hii_sum (Finset.range (n / 2 + 1)) 0 (2 * Real.pi)
                (fun j φ => coeffB (n - 2 * j) μ j *
                  (realize (H (n - 2 * j)) (spherePt θ φ) * realize (H n) (spherePt θ φ)))
                fun j _ =>
                  ((((hcont (H (n - 2 * j))).mul (hcont (H n))).comp
                    (continuous_spherePt.comp (continuous_const.prodMk continuous_id))).const_mul _).intervalIntegrable _ _]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by
                rw [intervalIntegral.integral_const_mul]; ring
            rw [hlin, hii_sum (Finset.range (n / 2 + 1)) 0 Real.pi
              (fun j θ => coeffB (n - 2 * j) μ j *
                ((∫ φ in (0 : ℝ)..(2 * Real.pi),
                  realize (H (n - 2 * j)) (spherePt θ φ) * realize (H n) (spherePt θ φ)) * Real.sin θ))
              fun j _ =>
                (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                  (f := fun θ φ => realize (H (n - 2 * j)) (spherePt θ φ) * realize (H n) (spherePt θ φ))
                  (((hcont (H (n - 2 * j))).mul (hcont (H n))).comp continuous_spherePt) _ _).mul
                  Real.continuous_sin).const_mul _).intervalIntegrable _ _]
            rw [Finset.sum_eq_single 0]
            · simp [coeffB_zero, l2Sq, sphereInt, pow_two]
            · intro j hj hne
              rw [intervalIntegral.integral_const_mul]
              have hdeg : n - 2 * j ≠ n := by
                have := Finset.mem_range.mp hj; omega
              change coeffB (n - 2 * j) μ j *
                sphereInt (fun x => realize (H (n - 2 * j)) x * realize (H n) x) = 0
              rw [harm_orthogonal (hH (n - 2 * j)).1 (hH (n - 2 * j)).2 (hH n).1 (hH n).2 hdeg,
                mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
          have hcs := sphereInt_cauchy_schwarz (hcont (polyOfPiece P n)) (hcont (H n))
          rw [horth] at hcs
          have hl2_le : l2Norm (realize (H n)) ≤ l2Norm (realize (polyOfPiece P n)) := by
            by_cases h0 : l2Norm (realize (H n)) = 0
            · rw [h0]; exact l2Norm_nonneg _
            · have hpos : 0 < l2Sq (realize (H n)) := by
                have hln : 0 < l2Norm (realize (H n)) := lt_of_le_of_ne (l2Norm_nonneg _) (Ne.symm h0)
                have hsq_eq : l2Norm (realize (H n)) ^ 2 = l2Sq (realize (H n)) :=
                  Real.sq_sqrt (l2Sq_nonneg (realize (H n)))
                nlinarith
              have hsq : l2Sq (realize (H n)) ≤ l2Sq (realize (polyOfPiece P n)) := by
                have : l2Sq (realize (H n)) * l2Sq (realize (H n)) ≤
                    l2Sq (realize (polyOfPiece P n)) * l2Sq (realize (H n)) := by
                  simpa [pow_two] using hcs
                exact le_of_mul_le_mul_right this hpos
              exact Real.sqrt_le_sqrt hsq
          have hpt_bd (θ φ : ℝ) : |realize (polyOfPiece P n) (spherePt θ φ)| ≤ M / s ^ n := by
            have hmem : s • spherePt θ φ ∈ ball 0 r := by
              rw [Taylor.ball_zero]
              refine ⟨hr.1, ?_⟩
              simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dot₃]
              have hsp : spherePt θ φ 0 * spherePt θ φ 0 + spherePt θ φ 1 * spherePt θ φ 1 +
                  spherePt θ φ 2 * spherePt θ φ 2 = 1 := by
                simpa [sq] using spherePt_norm_sq θ φ
              have hs_eq : s * (s * (spherePt θ φ 0 * spherePt θ φ 0 +
                  spherePt θ φ 1 * spherePt θ φ 1 + spherePt θ φ 2 * spherePt θ φ 2)) = s ^ 2 := by
                rw [hsp]; ring
              nlinarith [hs.1, hs.2, hs_eq]
            have h1 := hb n (s • spherePt θ φ) hmem
            rw [Real.norm_eq_abs, Taylor.piece_scale, abs_mul, abs_pow, abs_of_pos hs.1,
              ← realize_polyOfPiece P n (spherePt θ φ)] at h1
            exact (le_div_iff₀ (pow_pos hs.1 n)).mpr (by rwa [mul_comm])
          exact hl2_le.trans ((l2Norm_le_of_bound (hcont (polyOfPiece P n))
            (div_nonneg hM (pow_nonneg hs.1.le n)) hpt_bd).trans_eq (by ring))
        -- Take `n`-th roots and `limsup` over `n ≥ 1`
        have hconst : ∀ᶠ l : ℕ in atTop,
            ENNReal.ofReal (l2Norm (realize (H l)) ^ (1 / (l : ℝ))) ≤
              ENNReal.ofReal ((√(4 * Real.pi) * M + 1) ^ (1 / (l : ℝ)) / s) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with l hl
          refine ENNReal.ofReal_le_ofReal ?_
          have hlp : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
          have h1 : l2Norm (realize (H l)) ≤ (√(4 * Real.pi) * M + 1) / s ^ l :=
            (hnorm_n l).trans (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hs.1.le l))
          calc
            l2Norm (realize (H l)) ^ (1 / (l : ℝ))
                ≤ ((√(4 * Real.pi) * M + 1) / s ^ l) ^ (1 / (l : ℝ)) :=
                  Real.rpow_le_rpow (l2Norm_nonneg _) h1 (by positivity)
            _ = (√(4 * Real.pi) * M + 1) ^ (1 / (l : ℝ)) / (s ^ l) ^ (1 / (l : ℝ)) :=
                  Real.div_rpow (mul_nonneg (Real.sqrt_nonneg _) hM |> fun h => by linarith) (pow_nonneg hs.1.le l) _
            _ = (√(4 * Real.pi) * M + 1) ^ (1 / (l : ℝ)) / s := by
                  congr 1
                  rw [← Real.rpow_natCast s l, ← Real.rpow_mul hs.1.le,
                    mul_one_div_cancel hlp.ne', Real.rpow_one]
        have htend : Tendsto (fun l : ℕ =>
            ENNReal.ofReal ((√(4 * Real.pi) * M + 1) ^ (1 / (l : ℝ)) / s))
            atTop (𝓝 (ENNReal.ofReal (1 / s))) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          have hpos_c : 0 < √(4 * Real.pi) * M + 1 := by positivity
          have hexp : Tendsto (fun l : ℕ => (1 : ℝ) / (l : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          have hpow : Tendsto (fun l : ℕ => (√(4 * Real.pi) * M + 1) ^ (1 / (l : ℝ)))
              atTop (𝓝 ((√(4 * Real.pi) * M + 1) ^ (0 : ℝ))) :=
            (Real.continuousAt_const_rpow hpos_c.ne').tendsto.comp hexp
          simpa [Real.rpow_zero] using hpow.div_const s
        have hlim_rhs : Filter.limsup (fun l : ℕ =>
            ENNReal.ofReal ((√(4 * Real.pi) * M + 1) ^ (1 / (l : ℝ)) / s)) atTop =
            ENNReal.ofReal (1 / s) := htend.limsup_eq
        refine (Filter.limsup_le_limsup hconst).trans ?_
        rw [hlim_rhs, one_div, ENNReal.ofReal_inv_of_pos hs.1]
      -- Wait: take supremum over `s ∈ (0, r)`!
      by_contra hlt
      push Not at hlt
      obtain ⟨b, hb, hblt⟩ := exists_between hlt
      have hb_pos : 0 < b := lt_of_le_of_lt bot_le hb
      have hbt : b ≠ ⊤ := ne_top_of_lt hblt
      have hne_top : (ENNReal.ofReal r)⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr.1).ne'
      have hbr : r⁻¹ < b.toReal := by
        have := (ENNReal.toReal_lt_toReal hne_top hbt).mpr hb
        rwa [ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.1.le] at this
      have hbp : 0 < b.toReal := ENNReal.toReal_pos hb_pos.ne' hbt
      have hs_lt : b.toReal⁻¹ < r := (inv_lt_comm₀ hr.1 hbp).mp hbr
      obtain ⟨s, hs1, hs2⟩ := exists_between hs_lt
      have hs0 : 0 < s := (inv_pos.mpr hbp).trans hs1
      have hle_b : Filter.limsup (fun l : ℕ => ENNReal.ofReal (l2Norm (realize (H l)) ^ (1 / (l : ℝ)))) atTop ≤ b := by
        refine (hbd s ⟨hs0, hs2⟩).trans ?_
        have hle' : s⁻¹ ≤ b.toReal := ((inv_lt_comm₀ hs0 hbp).mpr hs1).le
        rw [← ENNReal.ofReal_inv_of_pos hs0, ← ENNReal.ofReal_toReal hbt]
        exact ENNReal.ofReal_le_ofReal hle'
      exact not_lt_of_ge hle_b hblt
    -- Take infimum over `r ∈ (0, R)`!
    unfold LimsupGrowth
    by_contra hlt
    push Not at hlt
    obtain ⟨b, hb, hblt⟩ := exists_between hlt
    have hb_pos : 0 < b := lt_of_le_of_lt bot_le hb
    have hbt : b ≠ ⊤ := ne_top_of_lt hblt
    have hbp : 0 < b.toReal := ENNReal.toReal_pos hb_pos.ne' hbt
    have hRinv : R⁻¹ < b.toReal := by
      have h2 : (ENNReal.ofReal R)⁻¹.toReal < b.toReal :=
        (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hR).ne') hbt).mpr hb
      rwa [ENNReal.toReal_inv, ENNReal.toReal_ofReal hR.le] at h2
    have hlt_R : b.toReal⁻¹ < R := (inv_lt_comm₀ hR hbp).mp hRinv
    obtain ⟨r, hr1, hr2⟩ := exists_between hlt_R
    have hr0 : 0 < r := (inv_pos.mpr hbp).trans hr1
    have hle_b : Filter.limsup (fun l : ℕ => ENNReal.ofReal (l2Norm (realize (H l)) ^ (1 / (l : ℝ)))) atTop ≤ b := by
      refine (hle_inv r ⟨hr0, hr2⟩).trans ?_
      rw [← ENNReal.ofReal_inv_of_pos hr0, ← ENNReal.ofReal_toReal hbt]
      exact ENNReal.ofReal_le_ofReal ((inv_lt_comm₀ hr0 hbp).mpr hr1).le
    exact not_lt_of_ge hle_b hblt
  · -- (⇐) `LimsupGrowth H R` ⇒ `Growth P R` via `sup_le_l2Norm`!
    intro hlim r hr
    obtain ⟨s, hrs, hsR⟩ := exists_between hr.2
    have hs0 : 0 < s := hr.1.trans hrs
    have hlt_inv : (ENNReal.ofReal R)⁻¹ < (ENNReal.ofReal s)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hR, ← ENNReal.ofReal_inv_of_pos hs0]
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hs0)).mpr (inv_strictAnti₀ hs0 hsR)
    have hev : ∀ᶠ l : ℕ in atTop,
        ENNReal.ofReal (l2Norm (realize (H l)) ^ (1 / (l : ℝ))) < (ENNReal.ofReal s)⁻¹ :=
      Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hlt_inv)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop 1))
    let C0 : ℝ := 1 + ∑ l ∈ Finset.range N, l2Norm (realize (H l)) * s ^ l
    have hC0 : 0 ≤ C0 := by
      refine add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => ?_)
      exact mul_nonneg (l2Norm_nonneg _) (pow_nonneg hs0.le l)
    have hHl_bd (l : ℕ) : l2Norm (realize (H l)) ≤ C0 / s ^ l := by
      by_cases hl : N ≤ l
      · have ⟨hlt, hge1⟩ := hN l hl
        have hlp : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hge1
        rw [← ENNReal.ofReal_inv_of_pos hs0] at hlt
        have hr_lt : l2Norm (realize (H l)) ^ (1 / (l : ℝ)) < s⁻¹ :=
          (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hs0)).mp hlt
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (l2Norm_nonneg _) _) hr_lt.le hlp.le
        rw [← Real.rpow_mul (l2Norm_nonneg _), one_div_mul_cancel hlp.ne', Real.rpow_one,
          Real.rpow_natCast, inv_pow] at hpow
        exact hpow.trans (by
          rw [inv_eq_one_div]
          have hsnn : 0 ≤ ∑ k ∈ Finset.range N, l2Norm (realize (H k)) * s ^ k :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (l2Norm_nonneg _) (pow_nonneg hs0.le _)
          exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hs0.le l))
      · have hmem : l ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun k => l2Norm (realize (H k)) * s ^ k)
          (fun _ _ => mul_nonneg (l2Norm_nonneg _) (pow_nonneg hs0.le _)) hmem
        exact (le_div_iff₀ (pow_pos hs0 l)).mpr (by linarith)
    let ρ := r / s
    have hρ0 : 0 < ρ := div_pos hr.1 hs0
    have hρ1 : ρ < 1 := (div_lt_one hs0).mpr hrs
    -- Bound `(n + 1)^2 * ρ^n` uniformly by a constant `K`:
    have htend0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * ρ ^ n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ρ ^ n) atTop (𝓝 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one 2 hρ0.le hρ1
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) * ρ ^ n) atTop (𝓝 0) := by
        simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hρ0.le hρ1
      have h3 : Tendsto (fun n : ℕ => ρ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
      have hs0' := (h1.add (h2.const_mul 2)).add h3
      rw [show (0 : ℝ) + 2 * 0 + 0 = 0 by ring] at hs0'
      exact hs0'.congr fun n => by ring
    obtain ⟨K, hK⟩ := (htend0.isBoundedUnder_le)
    obtain ⟨N', hN'⟩ := Filter.eventually_atTop.mp hK
    let K' := max (max K 0) (∑ n ∈ Finset.range N', ((n : ℝ) + 1) ^ 2 * ρ ^ n)
    have hK'_bd (n : ℕ) : ((n : ℝ) + 1) ^ 2 * ρ ^ n ≤ K' := by
      by_cases hn : N' ≤ n
      · exact (hN' n hn).trans ((le_max_left K 0).trans (le_max_left _ _))
      · exact (Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ρ ^ k)
          (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    refine ⟨Real.exp 1 * C0 * K' * Real.exp (|μ| * s ^ 2 / 4), by positivity, fun n x hx => ?_⟩
    rw [Real.norm_eq_abs, ← realize_polyOfPiece P n x, hP n]
    unfold helmPoly realize
    rw [map_sum]
    have hx_le : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ r ^ 2 := by
      have := (Taylor.ball_zero.mp hx).2; simpa [dot₃, sq] using this.le
    let xn := √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
    have hxn_le : xn ≤ r := (Real.sqrt_le_iff).mpr ⟨hr.1.le, hx_le⟩
    have hterm_bd (j : ℕ) (hj : j ∈ Finset.range (n / 2 + 1)) :
        |MvPolynomial.eval x (coeffB (n - 2 * j) μ j • (r2 ^ j * H (n - 2 * j)))| ≤
          Real.exp 1 * C0 * ((n : ℝ) + 1) ^ 2 * ρ ^ n * ((|μ| * s ^ 2 / 4) ^ j / (j.factorial : ℝ)) := by
      have hj2 : 2 * j ≤ n := by have := Finset.mem_range.mp hj; omega
      have hH_x : |realize (H (n - 2 * j)) x| ≤
          Real.exp 1 * ((n - 2 * j : ℕ) + 1 : ℝ) ^ 2 * (C0 / s ^ (n - 2 * j)) * r ^ (n - 2 * j) := by
        by_cases hxn0 : xn = 0
        · have hx0 : x = 0 := by
            have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0 := by
              have := Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
              nlinarith
            have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
            have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
            have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
            funext i; fin_cases i
            · exact h0
            · exact h1
            · exact h2
          rw [hx0]
          by_cases hd0 : n - 2 * j = 0
          · have hunit := sup_le_l2Norm (hH 0).1 (hH 0).2 (y := ![1, 0, 0]) (by norm_num)
            have hc : realize (H 0) 0 = realize (H 0) ![1, 0, 0] := by
              rw [eq_C_of_hom_zero (hH 0).1]; simp [realize]
            rw [hd0, hc, pow_zero, pow_zero, mul_one, div_one]
            exact hunit.trans (mul_le_mul_of_nonneg_left (by simpa using hHl_bd 0) (by positivity))
          · have h0 : realize (H (n - 2 * j)) 0 = 0 := by
              have := (hH (n - 2 * j)).1.eval_smul 0 0
              simpa [realize, zero_pow hd0] using this
            rw [h0, abs_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le (sq_nonneg _))
              (div_nonneg hC0 (pow_nonneg hs0.le _))) (pow_nonneg hr.1.le _)
        · have hxn_pos : 0 < xn := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hxn0)
          let y := xn⁻¹ • x
          have hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
            simp only [y, Pi.smul_apply, smul_eq_mul]
            have hsq := Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
            field_simp [hxn_pos.ne']; linarith
          have hsc : realize (H (n - 2 * j)) x = xn ^ (n - 2 * j) * realize (H (n - 2 * j)) y := by
            have := (hH (n - 2 * j)).1.eval_smul xn y
            have hyx : xn • y = x := smul_inv_smul₀ hxn_pos.ne' x
            rw [hyx] at this; simpa [realize, smul_eq_mul] using this
          rw [hsc, abs_mul, abs_pow, abs_of_pos hxn_pos]
          calc
            xn ^ (n - 2 * j) * |realize (H (n - 2 * j)) y|
                ≤ r ^ (n - 2 * j) * (Real.exp 1 * ((n - 2 * j : ℕ) + 1 : ℝ) ^ 2 * l2Norm (realize (H (n - 2 * j)))) :=
                  mul_le_mul (pow_le_pow_left₀ hxn_pos.le hxn_le _)
                    (sup_le_l2Norm (hH (n - 2 * j)).1 (hH (n - 2 * j)).2 hy) (abs_nonneg _) (pow_nonneg hr.1.le _)
            _ ≤ r ^ (n - 2 * j) * (Real.exp 1 * ((n - 2 * j : ℕ) + 1 : ℝ) ^ 2 * (C0 / s ^ (n - 2 * j))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hHl_bd (n - 2 * j)) (mul_nonneg (Real.exp_pos 1).le (sq_nonneg _)))
                    (pow_nonneg hr.1.le _)
            _ = Real.exp 1 * ((n - 2 * j : ℕ) + 1 : ℝ) ^ 2 * (C0 / s ^ (n - 2 * j)) * r ^ (n - 2 * j) := by ring
      have hdeg_le : ((n - 2 * j : ℕ) + 1 : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
        have : ((n - 2 * j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (2 * j)
        nlinarith [Nat.cast_nonneg (α := ℝ) (n - 2 * j)]
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C, map_mul, map_pow, abs_mul, abs_mul, abs_pow]
      have hr2_le : |MvPolynomial.eval x r2| ≤ r ^ 2 := by
        rw [show MvPolynomial.eval x r2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 from realize_r2 x,
          abs_of_nonneg (by positivity)]
        exact hx_le
      calc
        |coeffB (n - 2 * j) μ j| * (|MvPolynomial.eval x r2| ^ j * |realize (H (n - 2 * j)) x|)
            ≤ ((|μ| / 4) ^ j / (j.factorial : ℝ)) * ((r ^ 2) ^ j *
                (Real.exp 1 * ((n - 2 * j : ℕ) + 1 : ℝ) ^ 2 * (C0 / s ^ (n - 2 * j)) * r ^ (n - 2 * j))) :=
              mul_le_mul (abs_coeffB_le _ _ _)
                (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hr2_le _) hH_x (abs_nonneg _) (pow_nonneg (sq_nonneg r) j))
                (mul_nonneg (pow_nonneg (abs_nonneg _) j) (abs_nonneg _))
                (div_nonneg (pow_nonneg (div_nonneg (abs_nonneg μ) (by norm_num)) j) (Nat.cast_nonneg _))
        _ ≤ ((|μ| / 4) ^ j / (j.factorial : ℝ)) * ((r ^ 2) ^ j *
                (Real.exp 1 * ((n : ℝ) + 1) ^ 2 * (C0 / s ^ (n - 2 * j)) * r ^ (n - 2 * j))) := by
              have hc : 0 ≤ (|μ| / 4) ^ j / (j.factorial : ℝ) := by positivity
              have hr2p : 0 ≤ (r ^ 2) ^ j := by positivity
              have hc0p : 0 ≤ C0 / s ^ (n - 2 * j) := div_nonneg hC0 (pow_nonneg hs0.le _)
              have hrnp : 0 ≤ r ^ (n - 2 * j) := pow_nonneg hr.1.le _
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hdeg_le (Real.exp_pos 1).le) hc0p) hrnp) hr2p) hc
        _ = Real.exp 1 * C0 * ((n : ℝ) + 1) ^ 2 * ρ ^ n * ((|μ| * s ^ 2 / 4) ^ j / (j.factorial : ℝ)) := by
              have hpow_r : (r ^ 2) ^ j * r ^ (n - 2 * j) = r ^ n := by
                rw [← pow_mul, ← pow_add, show 2 * j + (n - 2 * j) = n by omega]
              have hpow_s : (s ^ 2) ^ j / s ^ n = (s ^ (n - 2 * j))⁻¹ := by
                have hsn : s ^ n = (s ^ 2) ^ j * s ^ (n - 2 * j) := by
                  rw [← pow_mul, ← pow_add, show 2 * j + (n - 2 * j) = n by omega]
                rw [hsn]; field_simp [hs0.ne']
              have hrho : ρ ^ n = r ^ n / s ^ n := div_pow r s n
              have hmu : (|μ| * s ^ 2 / 4) ^ j = (|μ| / 4) ^ j * (s ^ 2) ^ j := by
                rw [← mul_pow]; congr 1; ring
              rw [hrho, hmu]
              calc
                (|μ| / 4) ^ j / (j.factorial : ℝ) *
                    ((r ^ 2) ^ j * (Real.exp 1 * ((n : ℝ) + 1) ^ 2 * (C0 / s ^ (n - 2 * j)) * r ^ (n - 2 * j)))
                  = Real.exp 1 * C0 * ((n : ℝ) + 1) ^ 2 * ((r ^ 2) ^ j * r ^ (n - 2 * j)) *
                      (s ^ (n - 2 * j))⁻¹ * ((|μ| / 4) ^ j / (j.factorial : ℝ)) := by ring
                _ = Real.exp 1 * C0 * ((n : ℝ) + 1) ^ 2 * r ^ n *
                      ((s ^ 2) ^ j / s ^ n) * ((|μ| / 4) ^ j / (j.factorial : ℝ)) := by
                    rw [hpow_r, hpow_s]
                _ = Real.exp 1 * C0 * ((n : ℝ) + 1) ^ 2 * (r ^ n / s ^ n) *
                      ((|μ| / 4) ^ j * (s ^ 2) ^ j / (j.factorial : ℝ)) := by ring
    calc
      |∑ j ∈ Finset.range (n / 2 + 1), MvPolynomial.eval x (coeffB (n - 2 * j) μ j • (r2 ^ j * H (n - 2 * j)))|
          ≤ ∑ j ∈ Finset.range (n / 2 + 1),
              |MvPolynomial.eval x (coeffB (n - 2 * j) μ j • (r2 ^ j * H (n - 2 * j)))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n / 2 + 1),
              Real.exp 1 * C0 * ((n : ℝ) + 1) ^ 2 * ρ ^ n *
                ((|μ| * s ^ 2 / 4) ^ j / (j.factorial : ℝ)) :=
            Finset.sum_le_sum hterm_bd
      _ = Real.exp 1 * C0 * (((n : ℝ) + 1) ^ 2 * ρ ^ n) *
              ∑ j ∈ Finset.range (n / 2 + 1), (|μ| * s ^ 2 / 4) ^ j / (j.factorial : ℝ) := by
            rw [← Finset.mul_sum]; ring
      _ ≤ Real.exp 1 * C0 * K' * Real.exp (|μ| * s ^ 2 / 4) := by
            have hsum_exp : ∑ j ∈ Finset.range (n / 2 + 1),
                (|μ| * s ^ 2 / 4) ^ j / (j.factorial : ℝ) ≤ Real.exp (|μ| * s ^ 2 / 4) := by
              rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
              exact (Real.summable_pow_div_factorial _).sum_le_tsum _ fun _ _ => by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hK'_bd n) (by positivity))
              hsum_exp (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

/-- Solid-harmonic analytic continuation criterion on `B_R(0)` (`paper/heat1861.tex:465`):
a local real Helmholtz germ `Δf = μ f` at `0` with Taylor jet `P` extends to `ball 0 R`
iff its unique harmonic coefficients `H_l` satisfy `limsup_l ‖H_l‖_{L²(S²)}^{1/l} ≤ 1/R`,
and on `ball 0 R` the solid-harmonic expansion `∑_{l=0}^∞ H_l(x) B_l(μ |x|²)` converges
to the unique extension. -/
theorem extends_iff_solid_harmonic {f : Scalar} {P : Taylor.Jets} {μ R : ℝ} (hR : 0 < R)
    (hP : HasFPowerSeriesAt f P 0) (he : ∀ᶠ y in 𝓝 0, laplacian f y = μ * f y) :
    ∃! H : ℕ → Poly,
      (∀ l, (H l).IsHomogeneous l ∧ lap (H l) = 0) ∧
      (∀ n, polyOfPiece P n = helmPoly μ H n) ∧
      ((∃ g, EigenOn (ball 0 R) g μ ∧ g =ᶠ[𝓝 0] f) ↔ LimsupGrowth H R) ∧
      (∀ g, EigenOn (ball 0 R) g μ → g =ᶠ[𝓝 0] f → ∀ x ∈ ball 0 R,
        HasSum (fun l => realize (H l) x * radialB l μ (realize r2 x)) (g x)) := by
  obtain ⟨H, ⟨hH, hPe⟩, huniq⟩ := helmPoly_unique μ (polyOfPiece_hom P) (polyOfPiece_helm hP he)
  refine ⟨H, ⟨hH, hPe, ?_, ?_⟩, fun H' ⟨hH', hPe', _, _⟩ => huniq H' ⟨hH', hPe'⟩⟩
  · exact (Taylor.extends_iff hP he).trans (growth_iff_limsup hR hH hPe)
  · intro g hg hgf x hx
    have hG : Taylor.Growth P R := (Taylor.extends_iff hP he).mp ⟨g, hg, hgf⟩
    have hlim : LimsupGrowth H R := (growth_iff_limsup hR hH hPe).mp hG
    have hexp : HasSum (fun n => Taylor.piece P n x) (g x) := by
      simpa [sub_zero] using Taylor.expansion (hP.congr hgf.symm) hg hx
    -- Rearrange the double series `∑_{l, j} coeffB l μ j * r2(x)^j * H_l(x)` absolutely!
    obtain ⟨r, hr, hxr⟩ := Taylor.ball_shrink hx
    obtain ⟨s, hrs, hsR⟩ := exists_between hr.2
    have hs0 : 0 < s := hr.1.trans hrs
    have hlt_inv : (ENNReal.ofReal R)⁻¹ < (ENNReal.ofReal s)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hR, ← ENNReal.ofReal_inv_of_pos hs0]
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hs0)).mpr (inv_strictAnti₀ hs0 hsR)
    have hev : ∀ᶠ l : ℕ in atTop,
        ENNReal.ofReal (l2Norm (realize (H l)) ^ (1 / (l : ℝ))) < (ENNReal.ofReal s)⁻¹ :=
      Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hlt_inv)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop 1))
    let C0 : ℝ := 1 + ∑ l ∈ Finset.range N, l2Norm (realize (H l)) * s ^ l
    have hC0 : 0 ≤ C0 :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (l2Norm_nonneg _) (pow_nonneg hs0.le _))
    have hHl_bd (l : ℕ) : l2Norm (realize (H l)) ≤ C0 / s ^ l := by
      by_cases hl : N ≤ l
      · have ⟨hlt, hge1⟩ := hN l hl
        have hlp : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hge1
        rw [← ENNReal.ofReal_inv_of_pos hs0] at hlt
        have hr_lt : l2Norm (realize (H l)) ^ (1 / (l : ℝ)) < s⁻¹ :=
          (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hs0)).mp hlt
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (l2Norm_nonneg _) _) hr_lt.le hlp.le
        rw [← Real.rpow_mul (l2Norm_nonneg _), one_div_mul_cancel hlp.ne', Real.rpow_one,
          Real.rpow_natCast, inv_pow] at hpow
        exact hpow.trans (by
          rw [inv_eq_one_div]
          have hsnn : 0 ≤ ∑ k ∈ Finset.range N, l2Norm (realize (H k)) * s ^ k :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (l2Norm_nonneg _) (pow_nonneg hs0.le _)
          exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hs0.le l))
      · have hle : l2Norm (realize (H l)) * s ^ l ≤
            ∑ k ∈ Finset.range N, l2Norm (realize (H k)) * s ^ k :=
          Finset.single_le_sum (f := fun k => l2Norm (realize (H k)) * s ^ k)
            (fun _ _ => mul_nonneg (l2Norm_nonneg _) (pow_nonneg hs0.le _))
            (Finset.mem_range.mpr (Nat.lt_of_not_ge hl))
        exact (le_div_iff₀ (pow_pos hs0 l)).mpr (by linarith)
    let term : ℕ × ℕ → ℝ := fun p => coeffB p.1 μ p.2 * realize r2 x ^ p.2 * realize (H p.1) x
    have hxn_le : √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ r :=
      (Real.sqrt_le_iff).mpr ⟨hr.1.le, by simpa [dot₃, sq] using (Taylor.ball_zero.mp hxr).2.le⟩
    have hH_abs (l : ℕ) : |realize (H l) x| ≤ Real.exp 1 * C0 * ((l : ℝ) + 1) ^ 2 * (r / s) ^ l := by
      let xn := √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
      by_cases hxn0 : xn = 0
      · have hx0 : x = 0 := by
          have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0 := by
            have := Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2); nlinarith
          have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          funext i; fin_cases i
          · exact h0
          · exact h1
          · exact h2
        rw [hx0]
        cases l with
        | zero =>
          have hc : realize (H 0) 0 = realize (H 0) ![1, 0, 0] := by
            rw [eq_C_of_hom_zero (hH 0).1]; simp [realize]
          rw [hc, pow_zero, mul_one]
          have := sup_le_l2Norm (hH 0).1 (hH 0).2 (y := ![1, 0, 0]) (by norm_num)
          exact this.trans (by
            have h0 : l2Norm (realize (H 0)) ≤ C0 := by simpa using hHl_bd 0
            simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
            exact mul_le_mul_of_nonneg_left h0 (Real.exp_pos 1).le)
        | succ l =>
          have h0 : realize (H (l + 1)) 0 = 0 := by
            have := (hH (l + 1)).1.eval_smul 0 0; simpa [realize] using this
          rw [h0, abs_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hC0) (sq_nonneg _))
            (pow_nonneg (div_nonneg hr.1.le hs0.le) _)
      · have hxn_pos : 0 < xn := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hxn0)
        let y := xn⁻¹ • x
        have hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
          simp only [y, Pi.smul_apply, smul_eq_mul]
          have hsq := Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
          field_simp [hxn_pos.ne']; linarith
        have hsc : realize (H l) x = xn ^ l * realize (H l) y := by
          have := (hH l).1.eval_smul xn y
          rw [smul_inv_smul₀ hxn_pos.ne' x] at this; simpa [realize, smul_eq_mul] using this
        rw [hsc, abs_mul, abs_pow, abs_of_pos hxn_pos, div_pow]
        calc
          xn ^ l * |realize (H l) y|
              ≤ r ^ l * (Real.exp 1 * ((l : ℝ) + 1) ^ 2 * (C0 / s ^ l)) :=
                mul_le_mul (pow_le_pow_left₀ hxn_pos.le hxn_le _)
                  ((sup_le_l2Norm (hH l).1 (hH l).2 hy).trans
                    (mul_le_mul_of_nonneg_left (hHl_bd l) (mul_nonneg (Real.exp_pos 1).le (sq_nonneg _))))
                  (abs_nonneg _) (pow_nonneg hr.1.le l)
          _ = Real.exp 1 * C0 * ((l : ℝ) + 1) ^ 2 * (r ^ l / s ^ l) := by ring
    have hsumm_l : Summable (fun l : ℕ => Real.exp 1 * C0 * ((l : ℝ) + 1) ^ 2 * (r / s) ^ l) := by
      have hρ0 : 0 < r / s := div_pos hr.1 hs0
      have hρ1 : r / s < 1 := (div_lt_one hs0).mpr hrs
      have h1 := summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_eq_abs, abs_of_pos hρ0])
      have h2 := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_pos hρ0])
      have h3 := summable_geometric_of_lt_one hρ0.le hρ1
      exact (((h1.add (h2.mul_left 2)).add h3).mul_left (Real.exp 1 * C0)).congr fun l => by ring
    have hsumm_j : Summable (fun j : ℕ => (|μ| * |realize r2 x| / 4) ^ j / (j.factorial : ℝ)) :=
      Real.summable_pow_div_factorial _
    have hsumm_term : Summable term := by
      refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ =>
          (Real.exp 1 * C0 * ((p.1 : ℝ) + 1) ^ 2 * (r / s) ^ p.1) *
          ((|μ| * |realize r2 x| / 4) ^ p.2 / (p.2.factorial : ℝ)))
        (hsumm_l.mul_of_nonneg hsumm_j
          (fun _ => mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hC0) (sq_nonneg _))
            (pow_nonneg (div_nonneg hr.1.le hs0.le) _))
          (fun _ => div_nonneg (pow_nonneg (div_nonneg (mul_nonneg (abs_nonneg μ) (abs_nonneg _)) (by norm_num)) _) (Nat.cast_nonneg _)))
        fun ⟨l, j⟩ => ?_
      simp only [term, Real.norm_eq_abs, abs_mul, abs_pow]
      calc
        |coeffB l μ j| * |realize r2 x| ^ j * |realize (H l) x|
            ≤ (((|μ| / 4) ^ j / (j.factorial : ℝ)) * |realize r2 x| ^ j) *
                (Real.exp 1 * C0 * ((l : ℝ) + 1) ^ 2 * (r / s) ^ l) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (abs_coeffB_le l j μ) (by positivity))
                (hH_abs l) (abs_nonneg _) (by positivity)
        _ = (Real.exp 1 * C0 * ((l : ℝ) + 1) ^ 2 * (r / s) ^ l) *
              ((|μ| * |realize r2 x| / 4) ^ j / (j.factorial : ℝ)) := by
              have : (|μ| / 4) ^ j * |realize r2 x| ^ j = (|μ| * |realize r2 x| / 4) ^ j := by
                rw [← mul_pow]; congr 1; ring
              rw [div_mul_eq_mul_div, this]; ring
    have htot_eq : ∑' p : ℕ × ℕ, term p = g x := by
      let e : (Σ n : ℕ, Fin (n / 2 + 1)) ≃ ℕ × ℕ :=
        { toFun := fun ⟨n, j⟩ => (n - 2 * j.1, j.1)
          invFun := fun ⟨l, j⟩ => ⟨l + 2 * j, ⟨j, by omega⟩⟩
          left_inv := fun ⟨n, ⟨j, hj⟩⟩ => by
            have h1 : n - 2 * j + 2 * j = n := by omega
            refine Sigma.ext h1 ?_
            have : ∀ (m : ℕ) (hm : m = n) (hjm : j < m / 2 + 1),
                HEq (⟨j, hjm⟩ : Fin (m / 2 + 1)) (⟨j, hj⟩ : Fin (n / 2 + 1)) := by
              rintro m rfl hjm; rfl
            exact this _ h1 _
          right_inv := fun ⟨l, j⟩ => by ext <;> dsimp; omega }
      have hsumm_sig : Summable (fun q : Σ n : ℕ, Fin (n / 2 + 1) => term (e q)) :=
        hsumm_term.comp_injective e.injective
      have hsub_tot : ∑' p : ℕ × ℕ, term p =
          ∑' n : ℕ, ∑ j ∈ Finset.range (n / 2 + 1), term (n - 2 * j, j) := by
        rw [← Equiv.tsum_eq e, hsumm_sig.tsum_sigma' (fun _ => Summable.of_finite)]
        refine tsum_congr fun n => ?_
        rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
        rfl
      have hpiece (n : ℕ) : ∑ j ∈ Finset.range (n / 2 + 1), term (n - 2 * j, j) =
          Taylor.piece P n x := by
        rw [← realize_polyOfPiece P n x, hPe n]
        unfold helmPoly realize
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [term, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C, map_pow, realize]
        rw [mul_assoc]
      rw [hsub_tot]
      simp_rw [hpiece]
      exact hexp.tsum_eq
    have hrow_eq (l : ℕ) : ∑' j : ℕ, term (l, j) = realize (H l) x * radialB l μ (realize r2 x) := by
      have : (fun j : ℕ => term (l, j)) =
          fun j => (coeffB l μ j * realize r2 x ^ j) * realize (H l) x := by
        funext j; dsimp only [term]
      rw [this, tsum_mul_right, mul_comm]; rfl
    have hrow_summ : Summable (fun l : ℕ => realize (H l) x * radialB l μ (realize r2 x)) := by
      refine Summable.of_norm_bounded (g := fun l : ℕ =>
          (Real.exp 1 * C0 * ((l : ℝ) + 1) ^ 2 * (r / s) ^ l) * Real.exp (|μ| * |realize r2 x| / 4))
        (hsumm_l.mul_right _) fun l => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hH_abs l) (abs_radialB_le l μ (realize r2 x)) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hC0) (sq_nonneg _))
          (pow_nonneg (div_nonneg hr.1.le hs0.le) _))
    have hsum_val : ∑' l : ℕ, realize (H l) x * radialB l μ (realize r2 x) = g x := by
      rw [← htot_eq, hsumm_term.tsum_prod]
      exact tsum_congr fun l => (hrow_eq l).symm
    exact hsum_val ▸ hrow_summ.hasSum

end Heat.Helmholtz.SolidHarmonic
