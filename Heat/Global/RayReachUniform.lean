module

public import Heat.Global.RayReachGlobal
public import Heat.Flows.HeatUniform

@[expose] public section

/-! Joint spacetime continuity of the global holomorphic spatial extension `uC`,
uniform-on-`S² × J` Cauchy bounds for the conformal-lens ray series
(`prop:reach(2)` necessity, uniform version), and normal convergence / global
continuous extension from `limsup_n (sup_{S²×J} ‖P_n‖)^{1/n} ≤ 1` (`eq:reach-22`
sufficiency, continuous convergence half). -/

noncomputable section
namespace Heat.Global.RayReach
open Real Filter Set MeasureTheory Heat.Flows Heat.Flows.RayReach Heat.Flows.Thermal
open scoped Topology

private lemma euclNorm_le_sqrt3_norm' (x : Point) : euclNorm x ≤ √3 * ‖x‖ := by
  have hsq : normSq x ≤ 3 * ‖x‖ ^ 2 := by
    simp only [normSq, dotProduct, Fin.sum_univ_three]
    have hc (i : Fin 3) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
      have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x i)]) hi
    linarith [hc 0, hc 1, hc 2]
  rw [← sq_le_sq₀ (euclNorm_nonneg _) (by positivity), euclNorm_sq, mul_pow,
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact hsq

private lemma norm_le_euclNorm' (x : Point) : ‖x‖ ≤ euclNorm x := by
  refine (pi_norm_le_iff_of_nonneg (euclNorm_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (euclNorm_nonneg _), sq_abs, euclNorm_sq]
  simp only [normSq, dotProduct, Fin.sum_univ_three]
  fin_cases i
  · change x 0 ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  · change x 1 ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  · change x 2 ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma euclNorm_tri'' (u v : Point) : euclNorm (u + v) ≤ euclNorm u + euclNorm v := by
  rw [← sq_le_sq₀ (euclNorm_nonneg _) (add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _)),
    add_sq, euclNorm_sq, euclNorm_sq, euclNorm_sq]
  have hcs : u ⬝ᵥ v ≤ euclNorm u * euclNorm v := by
    have hsq : (u ⬝ᵥ v) ^ 2 ≤ normSq u * normSq v := by
      simp only [normSq, dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
        sq_nonneg (u 0 * v 2 - u 2 * v 0),
        sq_nonneg (u 1 * v 2 - u 2 * v 1)]
    have hm : (u ⬝ᵥ v) ^ 2 ≤ (euclNorm u * euclNorm v) ^ 2 := by
      rw [mul_pow, euclNorm_sq, euclNorm_sq]; exact hsq
    exact le_of_abs_le ((sq_le_sq.mp hm).trans_eq
      (abs_of_nonneg (mul_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _))))
  have hd : normSq (u + v) = normSq u + 2 * (u ⬝ᵥ v) + normSq v := by
    simp only [normSq, add_dotProduct, dotProduct_add, dotProduct_comm v u]; ring
  linarith

private lemma euclNorm_cont : Continuous euclNorm := by
  unfold euclNorm normSq
  exact Real.continuous_sqrt.comp (by
    simp only [dotProduct, Fin.sum_univ_three]
    fun_prop)

private lemma cSquareDist_cont : Continuous (fun p : (Fin 3 → ℂ) × Point => cSquareDist p.1 p.2) := by
  unfold cSquareDist
  simp_rw [Fin.sum_univ_three]
  fun_prop

private lemma cBall_re_in_openBallR' {R : ℝ} {X : Point} (hX : X ∈ openBallR R)
    {z : Fin 3 → ℂ} (hz : z ∈ cBall X ((R - euclNorm X) / 32)) :
    rePt z ∈ openBallR R := by
  change euclNorm (rePt z) < R
  have hz' : normSq (rePt z - X) + normSq (imPt z) < ((R - euclNorm X) / 32) ^ 2 := by
    rw [← cDistSq_eq_normSq]; exact hz
  have hD : 0 < R - euclNorm X := sub_pos.mpr hX
  have hdx : euclNorm (rePt z - X) < (R - euclNorm X) / 32 := by
    rw [← sq_lt_sq₀ (euclNorm_nonneg _) (by positivity), euclNorm_sq]
    linarith [normSq_nonneg (imPt z)]
  have htri : euclNorm (rePt z) ≤ euclNorm X + euclNorm (rePt z - X) := by
    simpa using euclNorm_tri'' X (rePt z - X)
  linarith

/-- Local joint continuity in `(t, z)` on `J ×ˢ cBall X (D(X)/32)` of the
holomorphic spatial extension matching `u t` on `B_R(0)`. -/
private lemma local_holomorphic_joint_continuous {R : ℝ} {I J : Set ℝ} {u : ℝ → Scalar}
    (h : ClassicalOn (openBallR R) I u) (hi : IsOpen I) (hJ : IsCompact J) (hJI : J ⊆ I)
    {X : Point} (hX : euclNorm X < R) :
    ∃ U : ℝ → (Fin 3 → ℂ) → ℂ,
      ContinuousOn (fun p : J × (Fin 3 → ℂ) => U p.1.1 p.2)
        (Set.univ ×ˢ cBall X ((R - euclNorm X) / 32)) ∧
      (∀ t ∈ J, DifferentiableOn ℂ (U t) (cBall X ((R - euclNorm X) / 32))) ∧
      (∀ t ∈ J, ∀ x ∈ openBallR R, toC x ∈ cBall X ((R - euclNorm X) / 32) →
        U t (toC x) = (u t x : ℂ)) := by
  set D : ℝ := R - euclNorm X
  have hD : 0 < D := sub_pos.mpr hX
  let χ : ContDiffBump X := ⟨D / 4, D / 2, by positivity, by linarith⟩
  have hsubB : tsupport (χ : Scalar) ⊆ openBallR R := by
    rw [χ.tsupport_eq]
    intro y hy
    change euclNorm y < R
    have hinf : ‖y - X‖ ≤ D / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have heuc : euclNorm (y - X) ≤ √3 * (D / 2) :=
      (euclNorm_le_sqrt3_norm' (y - X)).trans (by gcongr)
    have hsq3 : √3 < 2 := by
      rw [← sq_lt_sq₀ (sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have htri : euclNorm y ≤ euclNorm X + euclNorm (y - X) := by
      simpa using euclNorm_tri'' X (y - X)
    unfold D at heuc; nlinarith
  obtain ⟨δ, hδ, hlag⟩ := lag_margin hi hJ hJI
  set a : ℝ := δ / 2
  have ha : a ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  set K : Set Point := tsupport (χ : Scalar)
  set L : Set Point := tsupport (χ : Scalar) \ interior {y | (χ : Scalar) y = 1}
  have hl (t : ℝ) (ht : t ∈ J) :=
    localize (isOpen_openBallR R) hi h (χ.contDiff (n := 2)) χ.hasCompactSupport
      χ.eventuallyEq_one hsubB hδ (hlag t ht)
  obtain ⟨hv_jd, hd_jd⟩ := joint_data (isOpen_openBallR R) hi h (χ.contDiff (n := 2)) hsubB hlag
  set c : ℝ := (3 / 64 : ℝ) * D ^ 2
  have hc_pos : 0 < c := by positivity
  have hsep : ∀ z ∈ cBall X (D / 32), ∀ y ∈ L, c ≤ (cSquareDist z y).re := by
    intro z hz y hy
    rw [cSquareDist_re]
    have hz' : normSq (rePt z - X) + normSq (imPt z) < (D / 32) ^ 2 := by
      rw [← cDistSq_eq_normSq]; exact hz
    have him_le : normSq (imPt z) ≤ (D / 32) ^ 2 := by linarith [normSq_nonneg (rePt z - X)]
    have hre_le : euclNorm (rePt z - X) ≤ D / 32 := by
      rw [← sq_le_sq₀ (euclNorm_nonneg _) (by positivity), euclNorm_sq]
      linarith [normSq_nonneg (imPt z)]
    have hy_ge : D / 4 ≤ euclNorm (y - X) := by
      have hnot : y ∉ Metric.ball X (D / 4) := by
        intro hb
        have h1 : ∀ᶠ w in 𝓝 y, (χ : Scalar) w = 1 :=
          Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hb) fun w hw =>
            χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
        exact hy.2 (mem_interior_iff_mem_nhds.mpr h1)
      have hnorm_ge : D / 4 ≤ ‖y - X‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hnot
      exact hnorm_ge.trans (norm_le_euclNorm' (y - X))
    have hy_re_ge : (7 / 32 : ℝ) * D ≤ euclNorm (y - rePt z) := by
      have htri : euclNorm (y - X) ≤ euclNorm (y - rePt z) + euclNorm (rePt z - X) := by
        have heq : y - X = (y - rePt z) + (rePt z - X) := by abel
        rw [heq]; exact euclNorm_tri'' _ _
      linarith
    have hsq_ge : ((7 / 32 : ℝ) * D) ^ 2 ≤ squareDist (rePt z) y := by
      have : squareDist (rePt z) y = normSq (y - rePt z) := by
        simp [squareDist, normSq, dotProduct, Fin.sum_univ_three, sq]
      rw [this, ← euclNorm_sq]
      exact sq_le_sq' (by linarith [euclNorm_nonneg (y - rePt z)]) hy_re_ge
    unfold c; nlinarith
  have hdist_bd : ∀ z ∈ cBall X (D / 32), ∀ y ∈ K, ∀ i : Fin 3, ‖(y i : ℂ) - z i‖ ≤ D := by
    intro z hz y hy i
    have hz' : ‖z i - (X i : ℂ)‖ ^ 2 ≤ (D / 32) ^ 2 := by
      have hsum : ‖z i - (X i : ℂ)‖ ^ 2 ≤ cDistSq z X := by
        unfold cDistSq
        exact Finset.single_le_sum (fun k _ => sq_nonneg ‖z k - (X k : ℂ)‖) (Finset.mem_univ i)
      exact hsum.trans (le_of_lt hz)
    have hzx : ‖z i - (X i : ℂ)‖ ≤ D / 32 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]; exact hz'
    have hyx : ‖(y i : ℂ) - (X i : ℂ)‖ ≤ D / 2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      have hy' : ‖y - X‖ ≤ D / 2 := by
        change y ∈ tsupport (χ : Scalar) at hy
        rw [χ.tsupport_eq] at hy
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      exact (norm_le_pi_norm (y - X) i).trans hy'
    calc ‖(y i : ℂ) - z i‖ = ‖((y i : ℂ) - (X i : ℂ)) - (z i - (X i : ℂ))‖ := by ring_nf
      _ ≤ ‖(y i : ℂ) - (X i : ℂ)‖ + ‖z i - (X i : ℂ)‖ := norm_sub_le _ _
      _ ≤ D / 2 + D / 32 := add_le_add hyx hzx
      _ ≤ D := by linarith
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hK_comp : IsCompact K := χ.hasCompactSupport
  have hL_comp : IsCompact L := hK_comp.of_isClosed_subset
    (by rw [show L = K ∩ (interior {y | (χ : Scalar) y = 1})ᶜ from rfl]
        exact (isClosed_tsupport _).inter isOpen_interior.isClosed_compl)
    (fun _ hx => hx.1)
  have hK_fin : volume K < ⊤ := hK_comp.measure_lt_top
  have hS_meas : MeasurableSet (Icc (0 : ℝ) a ×ˢ L) :=
    isCompact_Icc.measurableSet.prod hL_comp.measurableSet
  have hS_fin : volume (Icc (0 : ℝ) a ×ˢ L) < ⊤ := (isCompact_Icc.prod hL_comp).measure_lt_top
  have hv_all_cont : Continuous (fun p : J × Point => masked χ u p.1 a p.2) :=
    continuous_iff_continuousAt.mpr fun p =>
      (hv_jd p.1 a ⟨ha.1.le, ha.2.le⟩ p.2).comp (f := fun q : J × Point => (q.1, a, q.2))
        (by fun_prop)
  have hdef_all_cont : ContinuousOn (fun p : J × ℝ × Point =>
      defect (masked χ u p.1) (masked χ (timeLap u) p.1) p.2.1 p.2.2)
      (Set.univ ×ˢ (Icc (0 : ℝ) a ×ˢ L)) := fun p hp =>
    (hd_jd p.1 p.2.1 ⟨hp.2.1.1, hp.2.1.2.trans ha.2.le⟩ p.2.2).continuousWithinAt
  obtain ⟨Mv, hMv⟩ := (isCompact_univ.prod hK_comp).exists_bound_of_continuousOn hv_all_cont.continuousOn
  obtain ⟨Md, hMd⟩ := (isCompact_univ.prod (isCompact_Icc.prod hL_comp)).exists_bound_of_continuousOn
    hdef_all_cont
  let U : ℝ → (Fin 3 → ℂ) → ℂ := fun t z =>
    localExtC (masked χ u t) (masked χ (timeLap u) t) a L z
  have havg_cont : ContinuousOn (fun p : J × (Fin 3 → ℂ) => averageC (masked χ u p.1.1) a p.2)
      (Set.univ ×ˢ cBall X (D / 32)) := by
    let Cv : ℝ := max Mv 0 * (a ^ 3)⁻¹ * Real.exp ((D / 32) ^ 2 * rate a)
    let Bv : Point → ℝ := K.indicator fun _ => Cv
    have hBv_int : Integrable Bv volume :=
      (integrableOn_const hK_fin.ne).integrable_indicator hK_comp.measurableSet
    refine MeasureTheory.continuousOn_of_dominated (bound := Bv) ?_ ?_ hBv_int ?_
    · intro p _
      have h1 : Continuous (fun y : Point => masked χ u p.1.1 a y) :=
        hv_all_cont.comp (continuous_const.prodMk continuous_id)
      have h2 : Continuous (fun y : Point => cSquareDist p.2 y) :=
        cSquareDist_cont.comp (continuous_const.prodMk continuous_id)
      exact (((Complex.continuous_ofReal.comp h1).mul
        (continuous_const (y := (((a ^ 3)⁻¹ : ℝ) : ℂ)))).mul
        (Complex.continuous_exp.comp
          ((h2.mul (continuous_const (y := ((rate a : ℝ) : ℂ)))).neg))).aestronglyMeasurable
    · intro p hp
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ K
      · simp only [Bv, Set.indicator_of_mem hy, Cv]
        have hvb : |masked χ u p.1.1 a y| ≤ max Mv 0 := by
          have := hMv (p.1, y) ⟨trivial, hy⟩
          rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
        have hre_ge : -((D / 32) ^ 2) ≤ (cSquareDist p.2 y).re := by
          rw [cSquareDist_re]
          have hz' : normSq (imPt p.2) ≤ (D / 32) ^ 2 := by
            have := (show normSq (rePt p.2 - X) + normSq (imPt p.2) < (D / 32) ^ 2 by
              rw [← cDistSq_eq_normSq]; exact hp.2)
            linarith [normSq_nonneg (rePt p.2 - X)]
          linarith [squareDist_nn (rePt p.2) y]
        have hexp : ‖Complex.exp (-(cSquareDist p.2 y * ((rate a : ℝ) : ℂ)))‖ ≤
            Real.exp ((D / 32) ^ 2 * rate a) := by
          rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          exact Real.exp_le_exp.mpr (by nlinarith [rate_nn a])
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (by positivity : 0 ≤ (a ^ 3)⁻¹)]
        gcongr
      · have h0 : masked χ u p.1.1 a y = 0 := by
          simp [masked, image_eq_zero_of_notMem_tsupport hy]
        simp [Bv, Set.indicator_of_notMem hy, h0]
    · refine Eventually.of_forall fun y => ?_
      have h1 : Continuous (fun p : J × (Fin 3 → ℂ) => masked χ u p.1.1 a y) :=
        hv_all_cont.comp (continuous_fst.prodMk continuous_const)
      have h2 : Continuous (fun p : J × (Fin 3 → ℂ) => cSquareDist p.2 y) :=
        cSquareDist_cont.comp (continuous_snd.prodMk continuous_const)
      exact (((Complex.continuous_ofReal.comp h1).mul
        (continuous_const (y := (((a ^ 3)⁻¹ : ℝ) : ℂ)))).mul
        (Complex.continuous_exp.comp
          ((h2.mul (continuous_const (y := ((rate a : ℝ) : ℂ)))).neg))).continuousOn
  have hdef_cont' : ContinuousOn
      (fun p : J × (Fin 3 → ℂ) => defectC (masked χ u p.1.1) (masked χ (timeLap u) p.1.1) a L p.2)
      (Set.univ ×ˢ cBall X (D / 32)) := by
    let Cd : ℝ := (1 / 2 : ℝ) * max Md 0 * c⁻¹
    have hcont_pt : ∀ q ∈ Icc (0 : ℝ) a ×ˢ L, ContinuousOn
        (fun r : J × (Fin 3 → ℂ) =>
          ((1 / 2 : ℝ) * defect (masked χ u r.1.1) (masked χ (timeLap u) r.1.1) q.1 q.2 : ℂ) *
            weightC q.1 (cSquareDist r.2 q.2))
        (Set.univ ×ˢ cBall X (D / 32)) := by
      intro q hq p hp
      have h1 : ContinuousWithinAt
          (fun r : J × (Fin 3 → ℂ) =>
            (((1 / 2 : ℝ) * defect (masked χ u r.1.1) (masked χ (timeLap u) r.1.1) q.1 q.2 : ℝ) : ℂ))
          (Set.univ ×ˢ cBall X (D / 32)) p :=
        (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul ((hd_jd p.1 q.1 ⟨hq.1.1, hq.1.2.trans ha.2.le⟩ q.2).comp
            (f := fun r : J × (Fin 3 → ℂ) => (r.1, q.1, q.2)) (by fun_prop)))).continuousWithinAt
      have h2 : ContinuousWithinAt
          (fun r : J × (Fin 3 → ℂ) => weightC q.1 (cSquareDist r.2 q.2))
          (Set.univ ×ˢ cBall X (D / 32)) p :=
        ContinuousWithinAt.comp
          (g := fun r : ℝ × ℂ => weightC r.1 r.2)
          (f := fun r : J × (Fin 3 → ℂ) => (q.1, cSquareDist r.2 q.2))
          (t := Set.univ ×ˢ {ζ : ℂ | c ≤ ζ.re})
          (weightC_continuous_of_re_pos hc_pos (q.1, cSquareDist p.2 q.2)
            ⟨trivial, hsep p.2 hp.2 q.2 hq.2⟩)
          (continuous_const.prodMk (cSquareDist_cont.comp
            (continuous_snd.prodMk continuous_const))).continuousAt.continuousWithinAt
          (fun r hr => ⟨trivial, hsep r.2 hr.2 q.2 hq.2⟩)
      exact (h1.congr (fun _ _ => by push_cast; rfl) (by push_cast; rfl)).mul h2
    refine MeasureTheory.continuousOn_of_dominated
      (μ := volume.restrict (Icc (0 : ℝ) a ×ˢ L)) (bound := fun _ => Cd) ?_ ?_
      (integrableOn_const hS_fin.ne) ((ae_restrict_mem hS_meas).mono hcont_pt)
    · intro p hp
      have h1 : ContinuousOn (fun q : ℝ × Point =>
          defect (masked χ u p.1.1) (masked χ (timeLap u) p.1.1) q.1 q.2) (Icc (0 : ℝ) a ×ˢ L) :=
        fun q hq => (hd_jd p.1 q.1 ⟨hq.1.1, hq.1.2.trans ha.2.le⟩ q.2).comp
          (f := fun r : ℝ × Point => (p.1, r.1, r.2)) (by fun_prop) |>.continuousWithinAt
      have h2 : ContinuousOn (fun q : ℝ × Point => weightC q.1 (cSquareDist p.2 q.2))
          (Icc (0 : ℝ) a ×ˢ L) := fun q hq =>
        ContinuousWithinAt.comp
          (g := fun r : ℝ × ℂ => weightC r.1 r.2)
          (f := fun q' : ℝ × Point => (q'.1, cSquareDist p.2 q'.2))
          (t := Set.univ ×ˢ {ζ : ℂ | c ≤ ζ.re})
          (weightC_continuous_of_re_pos hc_pos (q.1, cSquareDist p.2 q.2)
            ⟨trivial, hsep p.2 hp.2 q.2 hq.2⟩)
          (continuous_fst.prodMk (cSquareDist_cont.comp
            (continuous_const.prodMk continuous_snd))).continuousAt.continuousWithinAt
          (fun r hr => ⟨trivial, hsep p.2 hp.2 r.2 hr.2⟩)
      exact ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h1)).mul
        h2).aestronglyMeasurable hS_meas
    · intro p hp
      filter_upwards [ae_restrict_mem hS_meas] with q hq
      have hdb : |defect (masked χ u p.1.1) (masked χ (timeLap u) p.1.1) q.1 q.2| ≤ max Md 0 := by
        have := hMd (p.1, q) ⟨trivial, hq⟩
        rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
      have hwb : ‖weightC q.1 (cSquareDist p.2 q.2)‖ ≤ c⁻¹ :=
        norm_weightC_le hc_pos (hsep p.2 hp.2 q.2 hq.2)
      have hcast : ((1 / 2 : ℝ) * defect (masked χ u p.1.1) (masked χ (timeLap u) p.1.1) q.1 q.2 : ℂ) =
            (((1 / 2 : ℝ) * defect (masked χ u p.1.1) (masked χ (timeLap u) p.1.1) q.1 q.2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdb (by norm_num)) hwb (norm_nonneg _)
        (by positivity)
  refine ⟨U, ?_, ?_, ?_⟩
  · have heq : (fun p : J × (Fin 3 → ℂ) => U p.1.1 p.2) =
        fun p => (mass⁻¹ : ℂ) * (averageC (masked χ u p.1.1) a p.2 -
          defectC (masked χ u p.1.1) (masked χ (timeLap u) p.1.1) a L p.2) := rfl
    rw [heq]
    exact continuousOn_const.mul (havg_cont.sub hdef_cont')
  · intro t ht
    set v := masked χ u t
    set j := masked χ (timeLap u) t
    have hlt := hl t ht
    have havg_diff : DifferentiableOn ℂ (averageC v a) (cBall X (D / 32)) := by
      intro z₀ hz₀
      have hmem : cBall X (D / 32) ∈ 𝓝 z₀ := (isOpen_cBall X (D / 32)).mem_nhds hz₀
      obtain ⟨Cv, hCv⟩ := hlt.outer.exists_bound_of_continuousOn
        ((hlt.cv.slice (Ioo_subset_Icc_self ha)).continuousOn)
      have hexp_bd : ∀ z ∈ cBall X (D / 32), ∀ y ∈ K,
          ‖Complex.exp (-(cSquareDist z y * ((rate a : ℝ) : ℂ)))‖ ≤
            exp ((D / 32) ^ 2 * rate a) := by
        intro z hz y _
        rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, cSquareDist_re]
        have hz' : normSq (imPt z) ≤ (D / 32) ^ 2 := by
          have hcz : normSq (rePt z - X) + normSq (imPt z) < (D / 32) ^ 2 := by
            rw [← cDistSq_eq_normSq]; exact hz
          linarith [normSq_nonneg (rePt z - X)]
        exact exp_le_exp.mpr (by nlinarith [squareDist_nn (rePt z) y, rate_nn a])
      let F : (Fin 3 → ℂ) → Point → ℂ := fun z y =>
        (v a y * (a ^ 3)⁻¹ : ℂ) * Complex.exp (-(cSquareDist z y * ((rate a : ℝ) : ℂ)))
      let F' : (Fin 3 → ℂ) → Point → (Fin 3 → ℂ) →L[ℂ] ℂ := fun z y =>
        (F z y * ((2 * rate a : ℝ) : ℂ)) •
          ∑ i : Fin 3, ((y i : ℂ) - z i) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i
      set B0 : ℝ := (max Cv 0) * (a ^ 3)⁻¹ * exp ((D / 32) ^ 2 * rate a)
      set B1 : ℝ := B0 * (2 * rate a) * (3 * D)
      have hF_bd : ∀ z ∈ cBall X (D / 32), ∀ y, ‖F z y‖ ≤ K.indicator (fun _ => B0) y := by
        intro z hz y
        by_cases hy : y ∈ K
        · rw [Set.indicator_of_mem hy]
          simp only [F, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (a ^ 3)⁻¹)]
          have hv1 : ‖v a y‖ ≤ max Cv 0 := (hCv y hy).trans (le_max_left _ _)
          have : 0 ≤ (a ^ 3)⁻¹ := by positivity
          calc ‖v a y‖ * (a ^ 3)⁻¹ * ‖Complex.exp (-(cSquareDist z y * ((rate a : ℝ) : ℂ)))‖
              ≤ max Cv 0 * (a ^ 3)⁻¹ * exp ((D / 32) ^ 2 * rate a) := by
                gcongr; exact hexp_bd z hz y hy
            _ = B0 := rfl
        · rw [Set.indicator_of_notMem hy]
          have h0 : v a y = 0 := by
            simp [v, masked, image_eq_zero_of_notMem_tsupport hy]
          simp [F, h0]
      have hF'_bd : ∀ z ∈ cBall X (D / 32), ∀ y, ‖F' z y‖ ≤ K.indicator (fun _ => B1) y := by
        intro z hz y
        by_cases hy : y ∈ K
        · rw [Set.indicator_of_mem hy]
          apply ContinuousLinearMap.opNorm_le_bound _ (by
            have : 0 ≤ B0 := by positivity
            have : 0 ≤ rate a := rate_nn a
            positivity)
          intro w
          change ‖(F z y * ((2 * rate a : ℝ) : ℂ)) *
              ∑ i : Fin 3, ((y i : ℂ) - z i) * w i‖ ≤ B1 * ‖w‖
          have hsum : ‖∑ i : Fin 3, ((y i : ℂ) - z i) * w i‖ ≤ 3 * D * ‖w‖ := by
            calc ‖∑ i : Fin 3, ((y i : ℂ) - z i) * w i‖
                ≤ ∑ i : Fin 3, ‖(y i : ℂ) - z i‖ * ‖w i‖ :=
                  (norm_sum_le _ _).trans (by simp_rw [norm_mul]; rfl)
              _ ≤ ∑ _i : Fin 3, D * ‖w‖ :=
                  Finset.sum_le_sum fun i _ => mul_le_mul (hdist_bd z hz y hy i)
                    (norm_le_pi_norm w i) (norm_nonneg _) hD.le
              _ = 3 * D * ‖w‖ := by simp; ring
          have hf0 : ‖F z y‖ ≤ B0 := by simpa [Set.indicator_of_mem hy] using hF_bd z hz y
          calc ‖F z y * ((2 * rate a : ℝ) : ℂ) * ∑ i : Fin 3, ((y i : ℂ) - z i) * w i‖
              = ‖F z y‖ * (2 * rate a) * ‖∑ i : Fin 3, ((y i : ℂ) - z i) * w i‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (by linarith [rate_nn a])]
            _ ≤ B0 * (2 * rate a) * (3 * D * ‖w‖) := by
                have : 0 ≤ rate a := rate_nn a; gcongr
            _ = B1 * ‖w‖ := by ring
        · rw [Set.indicator_of_notMem hy]
          have h0 : v a y = 0 := by
            simp [v, masked, image_eq_zero_of_notMem_tsupport hy]
          have hz0 : F z y = 0 := by simp [F, h0]
          have hF'0 : F' z y = 0 := by apply ContinuousLinearMap.ext; intro w; simp [F', hz0]
          rw [hF'0, norm_zero]
      have hF_deriv : ∀ z ∈ cBall X (D / 32), ∀ y, HasFDerivAt (fun w => F w y) (F' z y) z := by
        intro z _ y
        have hcoord (i : Fin 3) :
            HasFDerivAt (fun w : Fin 3 → ℂ => ((y i : ℂ) - w i) ^ 2)
              (((-2 : ℂ) * ((y i : ℂ) - z i)) •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) z := by
          have hp := (hasFDerivAt_const (y i : ℂ) z).sub
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt (x := z))
          refine (hp.pow 2).congr_fderiv ?_
          apply ContinuousLinearMap.ext; intro w
          simp [ContinuousLinearMap.proj_apply, nsmul_eq_mul]
        have hd : HasFDerivAt (fun w : Fin 3 → ℂ => cSquareDist w y)
            (∑ i : Fin 3, ((-2 : ℂ) * ((y i : ℂ) - z i)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) z :=
          HasFDerivAt.fun_sum fun i _ => hcoord i
        refine (((hd.mul_const ((rate a : ℝ) : ℂ)).neg.cexp).const_mul (v a y * (a ^ 3)⁻¹ : ℂ)).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro w
        simp [F', F, Fin.sum_univ_three, ContinuousLinearMap.proj_apply]; ring
      have hF_meas (z : Fin 3 → ℂ) : AEStronglyMeasurable (F z) volume := by
        have h1 : Continuous (fun y : Point => (v a y : ℂ)) :=
          Complex.continuous_ofReal.comp (hlt.cv.slice (Ioo_subset_Icc_self ha))
        have h2 : Continuous (fun y : Point => cSquareDist z y) :=
          cSquareDist_cont.comp (continuous_const.prodMk continuous_id)
        exact ((h1.mul continuous_const).mul
          (Complex.continuous_exp.comp (h2.mul continuous_const).neg)).aestronglyMeasurable
      have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
        have h1 : Continuous (F z₀) := by
          have h1' : Continuous (fun y : Point => (v a y : ℂ)) :=
            Complex.continuous_ofReal.comp (hlt.cv.slice (Ioo_subset_Icc_self ha))
          have h2' : Continuous (fun y : Point => cSquareDist z₀ y) :=
            cSquareDist_cont.comp (continuous_const.prodMk continuous_id)
          exact (h1'.mul continuous_const).mul (Complex.continuous_exp.comp (h2'.mul continuous_const).neg)
        have hlin : Continuous (fun y : Point =>
            ∑ i : Fin 3, ((y i : ℂ) - z₀ i) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) := by
          simp_rw [Fin.sum_univ_three]; fun_prop
        exact ((h1.mul continuous_const).smul hlin).aestronglyMeasurable
      have hint_F : Integrable (F z₀) volume :=
        (integrableOn_const hK_fin.ne).integrable_indicator hlt.outer.measurableSet
          |>.mono' (hF_meas z₀) (Eventually.of_forall (hF_bd z₀ hz₀))
      have hint_B1 : Integrable (K.indicator (fun _ => B1)) volume :=
        (integrableOn_const hK_fin.ne).integrable_indicator hlt.outer.measurableSet
      exact (hasFDerivAt_integral_of_dominated_of_fderiv_le hmem
        (Eventually.of_forall hF_meas) hint_F hF'_meas
        (Eventually.of_forall fun y z hz => hF'_bd z hz y)
        hint_B1
        (Eventually.of_forall fun y z hz => hF_deriv z hz y)).differentiableAt.differentiableWithinAt
    have hdef_diff : DifferentiableOn ℂ (defectC v j a L) (cBall X (D / 32)) := by
      obtain ⟨Cd, hCd⟩ := (isCompact_Icc.prod hlt.shell).exists_bound_of_continuousOn
        (fun q hq => (hlt.ch q.1 (Icc_subset_Icc_right ha.2.le hq.1) q.2).continuousWithinAt)
      set Mdef : ℝ := (1 / 2 : ℝ) * max Cd 0
      have hdef_bd (q : ℝ × Point) (hq : q ∈ Icc 0 a ×ˢ L) :
          ‖((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ)‖ ≤ Mdef := by
        rw [show ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) =
              (((1 / 2 : ℝ) * defect v j q.1 q.2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 : |defect v j q.1 q.2| ≤ max Cd 0 := (hCd q hq).trans (le_max_left _ _)
        dsimp only [Mdef]; linarith
      set S : Set (ℝ × Point) := Icc (0 : ℝ) a ×ˢ L
      intro z₀ hz₀
      have hmem : cBall X (D / 32) ∈ 𝓝 z₀ := (isOpen_cBall X (D / 32)).mem_nhds hz₀
      let G : (Fin 3 → ℂ) → (ℝ × Point) → ℂ := fun w q =>
        ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) * weightC q.1 (cSquareDist w q.2)
      let G' : (Fin 3 → ℂ) → (ℝ × Point) → (Fin 3 → ℂ) →L[ℂ] ℂ := fun w q =>
        ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) • dWeightC q.1 q.2 w
      have hG_cont (w : Fin 3 → ℂ) (hw : w ∈ cBall X (D / 32)) : ContinuousOn (G w) S := by
        intro q hq
        have h1 : ContinuousAt (fun q' : ℝ × Point => ((1 / 2 : ℝ) * defect v j q'.1 q'.2 : ℂ)) q := by
          have hr : ContinuousAt (fun q' : ℝ × Point => (1 / 2 : ℝ) * defect v j q'.1 q'.2) q :=
            continuousAt_const.mul (hlt.ch q.1 (Icc_subset_Icc_right ha.2.le hq.1) q.2)
          exact (Complex.continuous_ofReal.continuousAt.comp hr).congr
            (Eventually.of_forall fun q' => by dsimp; push_cast; rfl)
        have h2 : ContinuousWithinAt (fun q' : ℝ × Point => weightC q'.1 (cSquareDist w q'.2)) S q :=
          ContinuousWithinAt.comp
            (g := fun p : ℝ × ℂ => weightC p.1 p.2)
            (f := fun q' : ℝ × Point => (q'.1, cSquareDist w q'.2))
            (t := Set.univ ×ˢ {ζ : ℂ | c ≤ ζ.re})
            (weightC_continuous_of_re_pos hc_pos (q.1, cSquareDist w q.2)
              ⟨trivial, hsep w hw q.2 hq.2⟩)
            (continuous_fst.prodMk (cSquareDist_cont.comp
              (continuous_const.prodMk continuous_snd))).continuousWithinAt
            (fun q' hq' => ⟨trivial, hsep w hw q'.2 hq'.2⟩)
        exact h1.continuousWithinAt.mul h2
      have hG'_cont (w : Fin 3 → ℂ) (hw : w ∈ cBall X (D / 32)) : ContinuousOn (G' w) S := by
        intro q hq
        have h1 : ContinuousAt (fun q' : ℝ × Point => ((1 / 2 : ℝ) * defect v j q'.1 q'.2 : ℂ)) q := by
          have hr : ContinuousAt (fun q' : ℝ × Point => (1 / 2 : ℝ) * defect v j q'.1 q'.2) q :=
            continuousAt_const.mul (hlt.ch q.1 (Icc_subset_Icc_right ha.2.le hq.1) q.2)
          exact (Complex.continuous_ofReal.continuousAt.comp hr).congr
            (Eventually.of_forall fun q' => by dsimp; push_cast; rfl)
        have hlin : Continuous (fun q' : ℝ × Point =>
            ∑ i : Fin 3, ((q'.2 i : ℂ) - w i) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) := by
          simp_rw [Fin.sum_univ_three]; fun_prop
        have hrw_cont : ContinuousWithinAt (fun q' : ℝ × Point =>
            weightC q'.1 (cSquareDist w q'.2) * ((2 * rate q'.1 : ℝ) : ℂ)) S q := by
          by_cases hs : q.1 = 0
          · rw [ContinuousWithinAt, show weightC q.1 (cSquareDist w q.2) * ((2 * rate q.1 : ℝ) : ℂ) = 0
              by simp [weightC, hs]]
            have hbd (q' : ℝ × Point) (hq' : q' ∈ S) :
                ‖weightC q'.1 (cSquareDist w q'.2) * ((2 * rate q'.1 : ℝ) : ℂ)‖ ≤
                  (54 / c ^ 3) * q'.1 ^ 2 := by
              by_cases hp0 : q'.1 = 0
              · simp [weightC, hp0]
              · set r := rate q'.1
                have hr_pos : 0 < r := by unfold r rate; positivity
                have hre := hsep w hw q'.2 hq'.2
                have h1' : exp (-((cSquareDist w q'.2).re * r)) ≤ exp (-(c * r)) :=
                  exp_le_exp.mpr (by nlinarith)
                have h3 : (c * r / 3) ^ 3 ≤ exp (c * r / 3) ^ 3 :=
                  pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (c * r / 3)]) 3
                rw [← exp_natCast_mul, show ((3 : ℕ) : ℝ) * (c * r / 3) = c * r by norm_num; ring] at h3
                have hcube : (c * r) ^ 3 * exp (-(c * r)) ≤ 27 := by
                  have h3' : (c * r) ^ 3 ≤ 27 * exp (c * r) := by linarith
                  calc (c * r) ^ 3 * exp (-(c * r)) ≤ (27 * exp (c * r)) * exp (-(c * r)) := by gcongr
                    _ = 27 := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
                rw [show weightC q'.1 (cSquareDist w q'.2) =
                      ((r : ℝ) : ℂ) * Complex.exp (-(cSquareDist w q'.2 * ((r : ℝ) : ℂ)))
                    by simp [weightC, hp0, r],
                  norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg hr_pos.le, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * r),
                  Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, mul_zero, sub_zero]
                have hrq : r * q'.1 ^ 2 = 1 := by unfold r rate; field_simp [hp0]
                have hstep : 2 * r ^ 2 * exp (-(c * r)) ≤ (54 / c ^ 3) * q'.1 ^ 2 := by
                  have : 2 * r ^ 2 * exp (-(c * r)) =
                      (2 / c ^ 3) * q'.1 ^ 2 * ((c * r) ^ 3 * exp (-(c * r))) := by
                    have h1'' : (c * r) ^ 3 * q'.1 ^ 2 = c ^ 3 * r ^ 2 := by
                      calc (c * r) ^ 3 * q'.1 ^ 2 = c ^ 3 * r ^ 2 * (r * q'.1 ^ 2) := by ring
                        _ = c ^ 3 * r ^ 2 := by rw [hrq, mul_one]
                    calc 2 * r ^ 2 * exp (-(c * r))
                        = (2 / c ^ 3) * (c ^ 3 * r ^ 2) * exp (-(c * r)) := by field_simp [hc_pos.ne']
                      _ = (2 / c ^ 3) * ((c * r) ^ 3 * q'.1 ^ 2) * exp (-(c * r)) := by rw [h1'']
                      _ = (2 / c ^ 3) * q'.1 ^ 2 * ((c * r) ^ 3 * exp (-(c * r))) := by ring
                  rw [this]
                  calc (2 / c ^ 3) * q'.1 ^ 2 * ((c * r) ^ 3 * exp (-(c * r)))
                      ≤ (2 / c ^ 3) * q'.1 ^ 2 * 27 :=
                        mul_le_mul_of_nonneg_left hcube (by positivity)
                    _ = (54 / c ^ 3) * q'.1 ^ 2 := by ring
                calc r * exp (-((cSquareDist w q'.2).re * r)) * (2 * r)
                    ≤ r * exp (-(c * r)) * (2 * r) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hr_pos.le) (by positivity)
                  _ = 2 * r ^ 2 * exp (-(c * r)) := by ring
                  _ ≤ (54 / c ^ 3) * q'.1 ^ 2 := hstep
            apply squeeze_zero_norm' (Eventually.mono self_mem_nhdsWithin hbd)
            have hc0 : Continuous (fun q' : ℝ × Point => (54 / c ^ 3) * q'.1 ^ 2) := by fun_prop
            have ht : Tendsto (fun q' : ℝ × Point => (54 / c ^ 3) * q'.1 ^ 2) (𝓝 q) (𝓝 0) := by
              simpa [hs] using hc0.tendsto q
            exact ht.mono_left nhdsWithin_le_nhds
          · have hct : ContinuousAt (fun q' : ℝ × Point =>
                ((rate q'.1 : ℝ) : ℂ) * Complex.exp (-(cSquareDist w q'.2 * ((rate q'.1 : ℝ) : ℂ))) *
                  ((2 * rate q'.1 : ℝ) : ℂ)) q := by
              unfold rate cSquareDist; fun_prop (disch := positivity)
            refine hct.continuousWithinAt.congr (fun q' _ => ?_) ?_
            · by_cases hp0 : q'.1 = 0 <;> simp [weightC, hp0, rate]
            · simp [weightC, hs]
        exact h1.continuousWithinAt.smul (hrw_cont.smul hlin.continuousWithinAt)
      have hG_bd (w : Fin 3 → ℂ) (hw : w ∈ cBall X (D / 32)) :
          ∀ᵐ q ∂(volume.restrict S), ‖G w q‖ ≤ Mdef * c⁻¹ := by
        filter_upwards [ae_restrict_mem hS_meas] with q hq
        rw [show G w q = ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) * weightC q.1 (cSquareDist w q.2) from rfl,
          norm_mul]
        exact mul_le_mul (hdef_bd q hq) (norm_weightC_le hc_pos (hsep w hw q.2 hq.2))
          (norm_nonneg _) (by positivity)
      have hG_meas (w : Fin 3 → ℂ) (hw : w ∈ cBall X (D / 32)) :
          AEStronglyMeasurable (G w) (volume.restrict S) :=
        (hG_cont w hw).aestronglyMeasurable hS_meas
      have hG'_meas : AEStronglyMeasurable (G' z₀) (volume.restrict S) :=
        (hG'_cont z₀ hz₀).aestronglyMeasurable hS_meas
      have hint_G : Integrable (G z₀) (volume.restrict S) :=
        (integrableOn_const hS_fin.ne).mono' (hG_meas z₀ hz₀) (hG_bd z₀ hz₀)
      exact (hasFDerivAt_integral_of_dominated_of_fderiv_le hmem
        (Eventually.mono hmem hG_meas) hint_G hG'_meas
        (by filter_upwards [ae_restrict_mem hS_meas] with q hq w hw
            rw [show G' w q = ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) • dWeightC q.1 q.2 w from rfl,
              norm_smul]
            exact mul_le_mul (hdef_bd q hq)
              (norm_dWeightC_le hc_pos (hsep w hw q.2 hq.2) (hdist_bd w hw q.2 hq.2.1) hD.le)
              (norm_nonneg _) (by positivity))
        (integrableOn_const hS_fin.ne)
        (Eventually.of_forall fun q w _ => (hasFDerivAt_weightC q.1 q.2 w).const_mul _)).differentiableAt.differentiableWithinAt
    exact (havg_diff.sub hdef_diff).const_mul (mass⁻¹ : ℂ)
  · intro t ht x _ hx
    have hsep_x : ∀ y ∈ L, c ≤ squareDist x y := by
      intro y hy
      have := hsep (toC x) hx y hy
      rwa [cSquareDist_toC, Complex.ofReal_re] at this
    dsimp only [U]
    rw [localExtC_eq_real (hl t ht) ha hc_pos hsep_x]
    have hχ1 : (χ : Scalar) x = 1 := by
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hcz : normSq (x - X) + normSq (imPt (toC x)) < (D / 32) ^ 2 := by
        change cDistSq (toC x) X < (D / 32) ^ 2 at hx
        rw [cDistSq_eq_normSq] at hx; exact hx
      have heuc : euclNorm (x - X) < D / 32 := by
        rw [← sq_lt_sq₀ (euclNorm_nonneg _) (by positivity), euclNorm_sq]
        linarith [normSq_nonneg (imPt (toC x))]
      exact (norm_le_euclNorm' (x - X)).trans (le_trans heuc.le (by change D / 32 ≤ D / 4; linarith))
    simp [masked, hχ1, lag]

/-- Global holomorphic spatial extension that is jointly continuous on `J ×ˢ domainC R`
for every compact `J ⊆ I`. -/
theorem global_holomorphic_joint_continuous {R : ℝ} {I J : Set ℝ} {u : ℝ → Scalar}
    (h : ClassicalOn (openBallR R) I u) (hi : IsOpen I) (hJ : IsCompact J) (hJI : J ⊆ I) :
    ∃ uC : ℝ → (Fin 3 → ℂ) → ℂ,
      ContinuousOn (fun p : J × (Fin 3 → ℂ) => uC p.1.1 p.2) (Set.univ ×ˢ domainC R) ∧
      (∀ t ∈ J, DifferentiableOn ℂ (uC t) (domainC R)) ∧
      (∀ t ∈ J, ∀ x ∈ openBallR R, uC t (toC x) = (u t x : ℂ)) := by
  classical
  have hloc (X : openBallR R) := local_holomorphic_joint_continuous h hi hJ hJI X.2
  choose U hU_cont hU_diff hU_real using hloc
  let uC : ℝ → (Fin 3 → ℂ) → ℂ := fun t z =>
    if hz : ∃ X : openBallR R, z ∈ cBall X.1 ((R - euclNorm X.1) / 32) then
      U hz.choose t z
    else 0
  have huC_eq (X : openBallR R) {t : ℝ} (ht : t ∈ J) {z : Fin 3 → ℂ}
      (hz : z ∈ cBall X.1 ((R - euclNorm X.1) / 32)) :
      uC t z = U X t z := by
    have hex : ∃ Y : openBallR R, z ∈ cBall Y.1 ((R - euclNorm Y.1) / 32) := ⟨X, hz⟩
    rw [show uC t z = U hex.choose t z from dite_eq_left hex]
    exact local_ext_unique (hU_diff hex.choose t ht) (hU_diff X t ht)
      (hU_real hex.choose t ht) (hU_real X t ht) hex.choose_spec hz
      (cBall_re_in_openBallR' X.2 hz)
  refine ⟨uC, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨X, hX, hpX⟩ := mem_iUnion₂.mp hp.2
    have hnhds : Set.univ ×ˢ cBall X ((R - euclNorm X) / 32) ∈ 𝓝 p :=
      (isOpen_univ.prod (isOpen_cBall X ((R - euclNorm X) / 32))).mem_nhds ⟨trivial, hpX⟩
    have hc : ContinuousAt (fun q : J × (Fin 3 → ℂ) => U ⟨X, hX⟩ q.1.1 q.2) p :=
      (hU_cont ⟨X, hX⟩).continuousAt hnhds
    have hev : (fun q : J × (Fin 3 → ℂ) => uC q.1.1 q.2) =ᶠ[𝓝 p]
        (fun q : J × (Fin 3 → ℂ) => U ⟨X, hX⟩ q.1.1 q.2) := by
      filter_upwards [hnhds] with q hq
      exact huC_eq ⟨X, hX⟩ q.1.2 hq.2
    exact (hc.congr hev.symm).continuousWithinAt
  · intro t ht z hz
    obtain ⟨X, hX, hzX⟩ := mem_iUnion₂.mp hz
    have hmem : cBall X ((R - euclNorm X) / 32) ∈ 𝓝 z :=
      (isOpen_cBall X ((R - euclNorm X) / 32)).mem_nhds hzX
    have hev : uC t =ᶠ[𝓝 z] U ⟨X, hX⟩ t := by
      filter_upwards [hmem] with w hw
      exact huC_eq ⟨X, hX⟩ ht hw
    exact (((hU_diff ⟨X, hX⟩ t ht).differentiableAt hmem).congr_of_eventuallyEq hev).differentiableWithinAt
  · intro t ht x hx
    have hmem : toC x ∈ cBall x ((R - euclNorm x) / 32) := by
      change cDistSq (toC x) x < ((R - euclNorm x) / 32) ^ 2
      have h0 : cDistSq (toC x) x = 0 := by simp [cDistSq, toC]
      rw [h0]; have : 0 < R - euclNorm x := sub_pos.mpr hx; positivity
    rw [huC_eq ⟨x, hx⟩ ht hmem]
    exact hU_real ⟨x, hx⟩ t ht x hx hmem

private lemma rayDist_cont {R : ℝ} {ξ : Point} : Continuous (fun θ : Point => rayDist R ξ θ) := by
  unfold rayDist
  have hdot : Continuous (fun θ : Point => ξ ⬝ᵥ θ) := by
    simp only [dotProduct, Fin.sum_univ_three]; fun_prop
  exact hdot.neg.add (Real.continuous_sqrt.comp ((hdot.pow 2).add continuous_const))

private lemma lensPoint_cont {R : ℝ} {ξ : Point} :
    ContinuousOn (fun p : Point × ℂ => lensPoint R ξ p.1 p.2)
      (Set.univ ×ˢ {w : ℂ | ‖w‖ < 1}) := by
  intro p hp
  have hg : ContinuousAt (lensMap (lensEps R ξ)) p.2 :=
    (lensMap_analyticOn p.2 hp.2).continuousAt
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  change ContinuousAt (fun q : Point × ℂ =>
    (ξ i : ℂ) + (rayDist R ξ q.1 : ℂ) * lensMap (lensEps R ξ) q.2 * (q.1 i : ℂ)) p
  exact continuousAt_const.add
    (((Complex.continuous_ofReal.continuousAt.comp (rayDist_cont.continuousAt.comp continuousAt_fst)).mul
      (hg.comp continuousAt_snd)).mul
      (Complex.continuous_ofReal.continuousAt.comp ((continuous_apply i).continuousAt.comp continuousAt_fst)))

private lemma sphere3_compact : IsCompact {θ : Point | normSq θ = 1} := by
  have hclosed : IsClosed {θ : Point | normSq θ = 1} :=
    isClosed_eq (by unfold normSq; simp only [dotProduct, Fin.sum_univ_three]; fun_prop)
      continuous_const
  have hsub : {θ : Point | normSq θ = 1} ⊆ Metric.closedBall (0 : Point) 1 := by
    intro θ hθ
    rw [Metric.mem_closedBall, dist_zero_right]
    have he : euclNorm θ = 1 := by unfold euclNorm; rw [hθ, sqrt_one]
    exact (norm_le_euclNorm' θ).trans_eq he
  exact (isCompact_closedBall (0 : Point) 1).of_isClosed_subset hclosed hsub

private lemma lens_mem_domainC {R : ℝ} {ξ θ : Point} (hR : 0 < R) (hξ : euclNorm ξ < R)
    (hθ : normSq θ = 1) {w : ℂ} (hw : ‖w‖ < 1) : lensPoint R ξ θ w ∈ domainC R := by
  obtain ⟨hX, hc⟩ := lens_complex_ball hR hξ hθ hw
  refine mem_biUnion hX ?_
  change cDistSq (lensPoint R ξ θ w) _ < ((R - euclNorm _) / 32) ^ 2
  have hD : 0 < R - euclNorm (ξ + ((lensMap (lensEps R ξ) w).re * rayDist R ξ θ) • θ) :=
    sub_pos.mpr hX
  calc cDistSq (lensPoint R ξ θ w) _
      < ((R - euclNorm _) / 64) ^ 2 := hc
    _ < ((R - euclNorm _) / 32) ^ 2 := by nlinarith

/-- Uniform-on-`S² × J` conformal-lens ray series and Cauchy bounds
(`prop:reach(2)` necessity, uniform version). -/
theorem ray_lens_uniform_series {R : ℝ} {I J : Set ℝ} {u : ℝ → Scalar}
    (h : ClassicalOn (openBallR R) I u) (hi : IsOpen I) (hJ : IsCompact J) (hJI : J ⊆ I)
    {ξ : Point} (hR : 0 < R) (hξ : euclNorm ξ < R) :
    ∃ (uC : ℝ → (Fin 3 → ℂ) → ℂ) (P : Point → ℝ → ℕ → ℂ),
      (∀ t ∈ J, DifferentiableOn ℂ (uC t) (domainC R)) ∧
      (∀ t ∈ J, ∀ x ∈ openBallR R, uC t (toC x) = (u t x : ℂ)) ∧
      (∀ θ, normSq θ = 1 → ∀ t ∈ J, ∀ w : ℂ, ‖w‖ < 1 →
        HasSum (fun n => P θ t n * w ^ n) (uC t (lensPoint R ξ θ w))) ∧
      (∀ θ, normSq θ = 1 → ∀ t ∈ J, ∀ r : ℝ, 0 ≤ r → r < rayDist R ξ θ →
        HasSum (fun n => P θ t n * (lensInv (lensEps R ξ) r (rayDist R ξ θ) : ℂ) ^ n)
          (u t (ξ + r • θ) : ℂ)) ∧
      (∀ s : ℝ, 0 < s → s < 1 →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ θ, normSq θ = 1 → ∀ t ∈ J, ∀ n : ℕ, ‖P θ t n‖ ≤ M / s ^ n) := by
  obtain ⟨uC, huC_cont, huC_diff, huC_real⟩ := global_holomorphic_joint_continuous h hi hJ hJI
  let P : Point → ℝ → ℕ → ℂ := fun θ t n =>
    (cauchyPowerSeries (fun w => uC t (lensPoint R ξ θ w)) 0 (1 / 2 : ℝ) n) (fun _ => 1)
  have hφ_diff (θ : Point) (hθ : normSq θ = 1) (t : ℝ) (ht : t ∈ J) :
      DifferentiableOn ℂ (fun w => uC t (lensPoint R ξ θ w)) {w : ℂ | ‖w‖ < 1} := by
    intro w hw
    have hlens : DifferentiableAt ℂ (lensPoint R ξ θ) w :=
      differentiableAt_pi.mpr fun i => by
        change DifferentiableAt ℂ
          (fun z : ℂ => (ξ i : ℂ) + (rayDist R ξ θ : ℂ) * lensMap (lensEps R ξ) z * (θ i : ℂ)) w
        exact (differentiableAt_const _).add
          (((differentiableAt_const _).mul (lensMap_analyticOn w hw).differentiableAt).mul
            (differentiableAt_const _))
    exact (((huC_diff t ht).differentiableAt
      ((isOpen_domainC R).mem_nhds (lens_mem_domainC hR hξ hθ hw))).comp w hlens).differentiableWithinAt
  have hce (θ : Point) (hθ : normSq θ = 1) (t : ℝ) (ht : t ∈ J)
      {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
      cauchyPowerSeries (fun w => uC t (lensPoint R ξ θ w)) 0 r₁ =
        cauchyPowerSeries (fun w => uC t (lensPoint R ξ θ w)) 0 r₂ := by
    let φ := fun w => uC t (lensPoint R ξ θ w)
    have hφ := hφ_diff θ hθ t ht
    let R₁ : NNReal := ⟨r₁, hr₁0.le⟩
    let R₂ : NNReal := ⟨r₂, hr₂0.le⟩
    have hcl₁ : Metric.closedBall (0 : ℂ) (R₁ : ℝ) ⊆ {z : ℂ | ‖z‖ < 1} := fun z hz => by
      have : ‖z‖ ≤ (R₁ : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact lt_of_le_of_lt this hr₁1
    have hcl₂ : Metric.closedBall (0 : ℂ) (R₂ : ℝ) ⊆ {z : ℂ | ‖z‖ < 1} := fun z hz => by
      have : ‖z‖ ≤ (R₂ : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact lt_of_le_of_lt this hr₂1
    exact ((hφ.mono hcl₁).diffContOnCl_ball Subset.rfl |>.hasFPowerSeriesOnBall
      (show (0 : NNReal) < R₁ from hr₁0)).hasFPowerSeriesAt.eq_formalMultilinearSeries
      ((hφ.mono hcl₂).diffContOnCl_ball Subset.rfl |>.hasFPowerSeriesOnBall
      (show (0 : NNReal) < R₂ from hr₂0)).hasFPowerSeriesAt
  have hsum (θ : Point) (hθ : normSq θ = 1) (t : ℝ) (ht : t ∈ J) {w : ℂ} (hw : ‖w‖ < 1) :
      HasSum (fun n => P θ t n * w ^ n) (uC t (lensPoint R ξ θ w)) := by
    let φ := fun z => uC t (lensPoint R ξ θ z)
    have hφ := hφ_diff θ hθ t ht
    let r : ℝ := (1 + ‖w‖) / 2
    have hr_gt : ‖w‖ < r := by dsimp [r]; linarith
    have hr_lt : r < 1 := by dsimp [r]; linarith
    have hr_pos : 0 < r := by linarith [norm_nonneg w]
    let R' : NNReal := ⟨r, hr_pos.le⟩
    have hcl : Metric.closedBall (0 : ℂ) (R' : ℝ) ⊆ {z : ℂ | ‖z‖ < 1} := fun z hz => by
      have : ‖z‖ ≤ (R' : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact lt_of_le_of_lt this hr_lt
    have hfps := ((hφ.mono hcl).diffContOnCl_ball Subset.rfl).hasFPowerSeriesOnBall
      (show (0 : NNReal) < R' from hr_pos)
    have hwb : w ∈ Metric.eball (0 : ℂ) (R' : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact_mod_cast (show ‖w‖ < r from hr_gt)
    have hs := hfps.hasSum hwb
    have heq_t (n : ℕ) : (cauchyPowerSeries φ 0 (R' : ℝ) n) (fun _ => w) = P θ t n * w ^ n := by
      rw [show (R' : ℝ) = r from rfl, hce θ hθ t ht hr_pos hr_lt (r₂ := 1 / 2) (by norm_num) (by norm_num)]
      have hsmul := (cauchyPowerSeries φ 0 (1 / 2 : ℝ) n).map_smul_univ
        (fun _ : Fin n => w) (fun _ => (1 : ℂ))
      simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at hsmul
      rw [hsmul, mul_comm]
    have hhs0 : HasSum (fun n => P θ t n * w ^ n) (uC t (lensPoint R ξ θ (0 + w))) :=
      hs.congr_fun fun n => (heq_t n).symm
    rwa [zero_add] at hhs0
  refine ⟨uC, P, huC_diff, huC_real, fun θ hθ t ht w hw => hsum θ hθ t ht hw, ?_, ?_⟩
  · intro θ hθ t ht r hr0 hr
    set ε := lensEps R ξ
    set d := rayDist R ξ θ
    have hε : 0 < ε := div_pos (sub_pos.mpr hξ) (by positivity)
    have hd : 0 < d := rayDist_pos hR hξ
    obtain ⟨hw0, hw1, hgw⟩ := lens_real_eq hε hd hr0 hr
    have hwnorm : ‖(lensInv ε r d : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hw0]; exact hw1
    have hhs := hsum θ hθ t ht hwnorm
    have hpt : lensPoint R ξ θ (lensInv ε r d : ℂ) = toC (ξ + r • θ) := by
      funext i
      simp only [lensPoint, toC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show lensEps R ξ = ε from rfl, show rayDist R ξ θ = d from rfl, hgw]
      push_cast
      have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp [hdne]
    rwa [hpt, huC_real t ht (ξ + r • θ) (ray_inside hR hξ hθ hr0 hr)] at hhs
  · intro s hs0 hs1
    let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
    let K3 : Set (Point × J × ℂ) :=
      {θ : Point | normSq θ = 1} ×ˢ (Set.univ ×ˢ Metric.sphere (0 : ℂ) s)
    have hK3_comp : IsCompact K3 := sphere3_compact.prod (isCompact_univ.prod (isCompact_sphere 0 s))
    have hmem_s (q : Point × J × ℂ) (hq : q ∈ K3) : ‖q.2.2‖ < 1 := by
      have : ‖q.2.2‖ = s := by simpa [Metric.mem_sphere, dist_zero_right] using hq.2.2
      linarith
    have hf_cont : ContinuousOn (fun q : Point × J × ℂ => uC q.2.1.1 (lensPoint R ξ q.1 q.2.2)) K3 := by
      intro q hq
      have h1 : ContinuousAt (fun r : Point × J × ℂ => r.2.1) q :=
        (continuous_fst.comp continuous_snd).continuousAt
      have h2 : ContinuousWithinAt (fun r : Point × J × ℂ => (r.1, r.2.2)) K3 q :=
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousWithinAt
      have h3 : ContinuousWithinAt (fun r : Point × J × ℂ => lensPoint R ξ r.1 r.2.2) K3 q :=
        ContinuousWithinAt.comp
          (g := fun r : Point × ℂ => lensPoint R ξ r.1 r.2)
          (f := fun r : Point × J × ℂ => (r.1, r.2.2))
          (t := Set.univ ×ˢ {w : ℂ | ‖w‖ < 1})
          (lensPoint_cont (q.1, q.2.2) ⟨trivial, hmem_s q hq⟩) h2
          (fun r hr => ⟨trivial, hmem_s r hr⟩)
      exact ContinuousWithinAt.comp
        (g := fun r : J × (Fin 3 → ℂ) => uC r.1.1 r.2)
        (f := fun r : Point × J × ℂ => (r.2.1, lensPoint R ξ r.1 r.2.2))
        (t := Set.univ ×ˢ domainC R)
        (huC_cont (q.2.1, lensPoint R ξ q.1 q.2.2)
          ⟨trivial, lens_mem_domainC hR hξ hq.1 (hmem_s q hq)⟩)
        (h1.continuousWithinAt.prodMk h3)
        (fun r hr => ⟨trivial, lens_mem_domainC hR hξ hr.1 (hmem_s r hr)⟩)
    obtain ⟨M, hM⟩ := hK3_comp.exists_bound_of_continuousOn hf_cont
    refine ⟨max M 0, le_max_right _ _, fun θ hθ t ht n => ?_⟩
    dsimp only [P]
    rw [hce θ hθ t ht (r₁ := 1 / 2) (by norm_num) (by norm_num) hs0 hs1, cauchyPowerSeries_apply]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hnorm_inv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      simp [norm_inv, abs_of_pos hpi]
    rw [smul_eq_mul, norm_mul, hnorm_inv]
    have hint := circleIntegral.norm_integral_le_of_norm_le_const
      (f := fun z : ℂ => (1 / (z - 0)) ^ n • (z - 0)⁻¹ • uC t (lensPoint R ξ θ z))
      (c := (0 : ℂ)) (R := s) (C := max M 0 / s ^ (n + 1)) hs0.le fun z hz => by
        have hz' : ‖z‖ = s := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        simp only [sub_zero, smul_eq_mul, norm_mul, norm_pow, norm_div, norm_one, norm_inv, hz']
        have hub : ‖uC t (lensPoint R ξ θ z)‖ ≤ max M 0 :=
          (hM (θ, ⟨t, ht⟩, z) ⟨hθ, trivial, hz⟩).trans (le_max_left _ _)
        calc (1 / s) ^ n * (s⁻¹ * ‖uC t (lensPoint R ξ θ z)‖)
            ≤ (1 / s) ^ n * (s⁻¹ * max M 0) := by gcongr
          _ = max M 0 / s ^ (n + 1) := by
            rw [one_div, inv_pow, ← mul_assoc, mul_comm (s ^ n)⁻¹ s⁻¹, ← mul_inv, ← pow_succ',
              div_eq_mul_inv, mul_comm]
    calc (2 * Real.pi)⁻¹ *
            ‖∮ z in C(0, s), (1 / (z - 0)) ^ n • (z - 0)⁻¹ • uC t (lensPoint R ξ θ z)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * s * (max M 0 / s ^ (n + 1))) := by gcongr
      _ = max M 0 / s ^ n := by field_simp [hpi.ne', hs0.ne']; ring

/-- Normal convergence / continuous extension half of `eq:reach-22` sufficiency:
if `P(θ, t, n)` is continuous on `S² × I`, independent of `θ` at `n = 0`, and
satisfies uniform-on-`S² × J` Cauchy bounds `‖P θ t n‖ ≤ M / s ^ n` for every
compact `J ⊆ I` and every `0 < s < 1`, then the conformal-lens series defines a
jointly continuous function on `I ×ˢ B_R(0)` converging absolutely and uniformly
on compact subsets of `B_R(0) × I`. -/
theorem ray_series_normal_conv {R : ℝ} {I : Set ℝ} {ξ e₀ : Point}
    (hR : 0 < R) (hξ : euclNorm ξ < R) (he₀ : normSq e₀ = 1) (hi : IsOpen I)
    (P : Point → ℝ → ℕ → ℂ)
    (hP_cont : ∀ n : ℕ, ContinuousOn (fun p : Point × ℝ => P p.1 p.2 n)
      ({θ : Point | normSq θ = 1} ×ˢ I))
    (hP0_indep : ∀ θ, normSq θ = 1 → ∀ t ∈ I, P θ t 0 = P e₀ t 0)
    (hP_bd : ∀ J : Set ℝ, IsCompact J → J ⊆ I → ∀ s : ℝ, 0 < s → s < 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ θ, normSq θ = 1 → ∀ t ∈ J, ∀ n : ℕ, ‖P θ t n‖ ≤ M / s ^ n) :
    let ε := lensEps R ξ
    let uExt : ℝ → Point → ℂ := fun t x =>
      if x = ξ then P e₀ t 0
      else let r := euclNorm (x - ξ)
           let θ := r⁻¹ • (x - ξ)
           ∑' n : ℕ, P θ t n * (lensInv ε r (rayDist R ξ θ) : ℂ) ^ n
    ContinuousOn (Function.uncurry uExt) (I ×ˢ openBallR R) ∧
    (∀ t ∈ I, uExt t ξ = P e₀ t 0) ∧
    (∀ t ∈ I, ∀ θ, normSq θ = 1 → ∀ r : ℝ, 0 < r → r < rayDist R ξ θ →
      HasSum (fun n => P θ t n * (lensInv ε r (rayDist R ξ θ) : ℂ) ^ n) (uExt t (ξ + r • θ))) := by
  intro ε uExt
  have hε : 0 < ε := div_pos (sub_pos.mpr hξ) (by positivity)
  have hunit {x : Point} (hx : x ≠ ξ) :
      0 < euclNorm (x - ξ) ∧ normSq ((euclNorm (x - ξ))⁻¹ • (x - ξ)) = 1 := by
    have hpos : 0 < euclNorm (x - ξ) := by
      by_contra h0; push Not at h0
      have hsq : normSq (x - ξ) = 0 := by
        rw [← euclNorm_sq, le_antisymm h0 (euclNorm_nonneg _)]; norm_num
      simp only [normSq, dotProduct, Pi.sub_apply, Fin.sum_univ_three] at hsq
      apply hx; funext i
      have hi' : (x i - ξ i) ^ 2 = 0 := by
        fin_cases i
        · change (x 0 - ξ 0) ^ 2 = 0; nlinarith [sq_nonneg (x 0 - ξ 0), sq_nonneg (x 1 - ξ 1), sq_nonneg (x 2 - ξ 2)]
        · change (x 1 - ξ 1) ^ 2 = 0; nlinarith [sq_nonneg (x 0 - ξ 0), sq_nonneg (x 1 - ξ 1), sq_nonneg (x 2 - ξ 2)]
        · change (x 2 - ξ 2) ^ 2 = 0; nlinarith [sq_nonneg (x 0 - ξ 0), sq_nonneg (x 1 - ξ 1), sq_nonneg (x 2 - ξ 2)]
      linarith [sq_eq_zero_iff.mp hi']
    refine ⟨hpos, ?_⟩
    unfold normSq
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      show (euclNorm (x - ξ))⁻¹ * (euclNorm (x - ξ))⁻¹ = (euclNorm (x - ξ) ^ 2)⁻¹ by ring,
      euclNorm_sq]
    exact inv_mul_cancel₀ (by rw [← euclNorm_sq]; positivity)
  have hlt_ray {x : Point} (hxB : x ∈ openBallR R) (hx : x ≠ ξ) :
      euclNorm (x - ξ) < rayDist R ξ ((euclNorm (x - ξ))⁻¹ • (x - ξ)) := by
    obtain ⟨hr, hθ⟩ := hunit hx
    set r := euclNorm (x - ξ)
    set θ := r⁻¹ • (x - ξ)
    have hx_eq : x = ξ + r • θ := by
      funext i; simp only [θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hne := hr.ne'; field_simp [hne]; simp [Pi.sub_apply]
    by_contra hge; push Not at hge
    have hbd : R ≤ euclNorm (ξ + r • θ) := by
      set d := rayDist R ξ θ
      have hd : 0 < d := rayDist_pos hR hξ
      have hcomb : normSq (ξ + r • θ) ≥ R ^ 2 := by
        have hdet : normSq (ξ + d • θ) = R ^ 2 := by
          rw [← euclNorm_sq, rayDist_exit hR hξ hθ]
        have hq (t : ℝ) : normSq (ξ + t • θ) = normSq ξ + 2 * (ξ ⬝ᵥ θ) * t + t ^ 2 := by
          simp only [normSq, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Fin.sum_univ_three] at hθ ⊢
          linear_combination t ^ 2 * hθ
        have hpos_d : 0 < ξ ⬝ᵥ θ + d := by
          unfold d rayDist
          have hsq : normSq ξ < R ^ 2 := by
            rw [← euclNorm_sq]; exact sq_lt_sq' (by linarith [euclNorm_nonneg ξ]) hξ
          have := Real.sqrt_pos.mpr (by linarith [sq_nonneg (ξ ⬝ᵥ θ)] :
            0 < (ξ ⬝ᵥ θ) ^ 2 + (R ^ 2 - normSq ξ))
          linarith
        rw [hq r]; rw [hq d] at hdet
        nlinarith [mul_nonneg (sub_nonneg.mpr hge) (by linarith : 0 ≤ 2 * (ξ ⬝ᵥ θ) + r + d)]
      rw [← sq_le_sq₀ hR.le (euclNorm_nonneg _), euclNorm_sq]; exact hcomb
    rw [← hx_eq] at hbd
    exact not_lt_of_ge hbd hxB
  have hterm_summable (θ : Point) (hθ : normSq θ = 1) (J : Set ℝ) (hJ : IsCompact J) (hJI : J ⊆ I)
      {t : ℝ} (ht : t ∈ J) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
      Summable (fun n : ℕ => P θ t n * (w : ℂ) ^ n) := by
    let s : ℝ := (1 + w) / 2
    have hs0 : 0 < s := by dsimp [s]; linarith
    have hs1 : s < 1 := by dsimp [s]; linarith
    have hws : w / s < 1 := (div_lt_one hs0).mpr (by dsimp [s]; linarith)
    obtain ⟨M, hM0, hM⟩ := hP_bd J hJ hJI s hs0 hs1
    refine Summable.of_norm_bounded (g := fun n : ℕ => M * (w / s) ^ n)
      ((summable_geometric_of_lt_one (div_nonneg hw0 hs0.le) hws).mul_left M) fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw0, div_pow]
    exact (mul_le_mul_of_nonneg_right (hM θ hθ t ht n) (pow_nonneg hw0 n)).trans_eq (by ring)
  refine ⟨?_, fun t _ => by simp [uExt], ?_⟩
  · -- Joint continuity on `I ×ˢ openBallR R`.
    intro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
    obtain ⟨ρt, hρt, hball_t⟩ := Metric.isOpen_iff.mp hi t₀ ht₀
    let J : Set ℝ := Metric.closedBall t₀ (ρt / 2)
    have hJ : IsCompact J := isCompact_closedBall t₀ (ρt / 2)
    have hJI : J ⊆ I := (Metric.closedBall_subset_ball (by linarith)).trans hball_t
    have hJ_nhds : J ∈ 𝓝 t₀ := Metric.closedBall_mem_nhds t₀ (half_pos hρt)
    by_cases hx_eq : x₀ = ξ
    · rw [ContinuousWithinAt, hx_eq, show Function.uncurry uExt (t₀, ξ) = P e₀ t₀ 0 by simp [uExt]]
      obtain ⟨M, hM0, hM⟩ := hP_bd J hJ hJI (1 / 2) (by norm_num) (by norm_num)
      rw [Metric.tendsto_nhds]
      intro η hη
      have h0_cont : ContinuousAt (fun t : ℝ => P e₀ t 0) t₀ :=
        ((hP_cont 0).comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht => ⟨he₀, ht⟩).continuousAt (hi.mem_nhds ht₀)
      have ht_close : ∀ᶠ t in 𝓝 t₀, t ∈ J ∧ dist (P e₀ t 0) (P e₀ t₀ 0) < η / 2 :=
        Filter.Eventually.and hJ_nhds (Metric.tendsto_nhds.mp h0_cont.tendsto (η / 2) (half_pos hη))
      set δ : ℝ := R - euclNorm ξ
      have hδ : 0 < δ := sub_pos.mpr hξ
      have htail_lim : Tendsto (fun r : ℝ =>
          let w := 1 - (1 - r / δ) ^ ε⁻¹
          M * (2 * w) / (1 - 2 * w)) (𝓝 0) (𝓝 0) := by
        have hwc : ContinuousAt (fun r : ℝ => 1 - (1 - r / δ) ^ ε⁻¹) 0 :=
          continuousAt_const.sub ((continuousAt_const.sub (continuousAt_id.div_const δ)).rpow_const
            (Or.inl (by simp)))
        have hfc : ContinuousAt (fun r : ℝ =>
            M * (2 * (1 - (1 - r / δ) ^ ε⁻¹)) / (1 - 2 * (1 - (1 - r / δ) ^ ε⁻¹))) 0 :=
          (continuousAt_const.mul (continuousAt_const.mul hwc)).div
            (continuousAt_const.sub (continuousAt_const.mul hwc)) (by simp)
        simpa using hfc.tendsto
      have hw_lim : Tendsto (fun r : ℝ => 1 - (1 - r / δ) ^ ε⁻¹) (𝓝 0) (𝓝 0) := by
        have hwc : ContinuousAt (fun r : ℝ => 1 - (1 - r / δ) ^ ε⁻¹) 0 :=
          continuousAt_const.sub ((continuousAt_const.sub (continuousAt_id.div_const δ)).rpow_const
            (Or.inl (by simp)))
        simpa using hwc.tendsto
      have hx_close : ∀ᶠ x in 𝓝 ξ, x ∈ openBallR R ∧
          euclNorm (x - ξ) < δ / 2 ∧
          1 - (1 - euclNorm (x - ξ) / δ) ^ ε⁻¹ ≤ 1 / 4 ∧
          M * (2 * (1 - (1 - euclNorm (x - ξ) / δ) ^ ε⁻¹)) /
            (1 - 2 * (1 - (1 - euclNorm (x - ξ) / δ) ^ ε⁻¹)) < η / 2 := by
        have hnorm_t : Tendsto (fun x : Point => euclNorm (x - ξ)) (𝓝 ξ) (𝓝 0) := by
          have hc : Continuous (fun x : Point => euclNorm (x - ξ)) :=
            euclNorm_cont.comp (continuous_id.sub continuous_const)
          simpa [euclNorm, normSq] using hc.tendsto ξ
        refine Filter.Eventually.and ((isOpen_openBallR R).mem_nhds hξ) ?_
        refine Filter.Eventually.and (hnorm_t.eventually (gt_mem_nhds (half_pos hδ))) ?_
        refine Filter.Eventually.and ((hw_lim.comp hnorm_t).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))) ?_
        exact (htail_lim.comp hnorm_t).eventually (gt_mem_nhds (half_pos hη))
      filter_upwards [nhdsWithin_le_nhds (prod_mem_nhds ht_close hx_close)] with ⟨t, x⟩ ⟨⟨htJ, htd⟩, ⟨hxB, hxδ, hwq, htail⟩⟩
      by_cases hxξ : x = ξ
      · subst hxξ; simpa [uExt] using htd.trans (by linarith)
      · obtain ⟨hr, hθ⟩ := hunit hxξ
        set r := euclNorm (x - ξ)
        set θ := r⁻¹ • (x - ξ)
        have hd_ge : δ ≤ rayDist R ξ θ := by
          have htri : R ≤ euclNorm ξ + rayDist R ξ θ := by
            have := euclNorm_tri'' ξ (rayDist R ξ θ • θ)
            rw [rayDist_exit hR hξ hθ] at this
            have hsm : euclNorm (rayDist R ξ θ • θ) = rayDist R ξ θ := by
              unfold euclNorm normSq
              rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
                show θ ⬝ᵥ θ = 1 from hθ, mul_one, ← sq, sqrt_sq (rayDist_pos hR hξ).le]
            rwa [hsm] at this
          unfold δ; linarith
        have hrad_le : r / rayDist R ξ θ ≤ r / δ :=
          div_le_div_of_nonneg_left hr.le hδ hd_ge
        set w := lensInv ε r (rayDist R ξ θ)
        have hlt_r := hlt_ray hxB hxξ
        have hw0 : 0 ≤ w := by
          unfold w lensInv
          have : (1 - r / rayDist R ξ θ) ^ ε⁻¹ ≤ 1 :=
            rpow_le_one (sub_nonneg.mpr ((div_lt_one (rayDist_pos hR hξ)).mpr hlt_r).le)
              (sub_le_self 1 (div_nonneg hr.le (rayDist_pos hR hξ).le)) (inv_nonneg.mpr hε.le)
          linarith
        have hw_le : w ≤ 1 - (1 - r / δ) ^ ε⁻¹ := by
          unfold w lensInv
          have hbase : 0 ≤ 1 - r / δ := by linarith [(div_lt_one hδ).mpr (show r < δ by linarith)]
          have := rpow_le_rpow hbase (by linarith : 1 - r / δ ≤ 1 - r / rayDist R ξ θ)
            (inv_nonneg.mpr hε.le)
          linarith
        have hw_q : w ≤ 1 / 4 := hw_le.trans hwq
        have hs := hterm_summable θ hθ J hJ hJI htJ hw0 (by linarith)
        have hdiff : ‖uExt t x - P e₀ t 0‖ ≤ M * (2 * w) / (1 - 2 * w) := by
          rw [show uExt t x = ∑' n : ℕ, P θ t n * (w : ℂ) ^ n by simp [uExt, hxξ, r, θ, w]]
          have hsplit := hs.tsum_eq_zero_add
          rw [hsplit, pow_zero, mul_one, hP0_indep θ hθ t (hJI htJ), add_sub_cancel_left]
          have hbd_k (k : ℕ) : ‖P θ t (k + 1) * (w : ℂ) ^ (k + 1)‖ ≤ M * (2 * w) ^ (k + 1) := by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw0]
            have h1 := hM θ hθ t htJ (k + 1)
            calc ‖P θ t (k + 1)‖ * w ^ (k + 1)
                ≤ (M / (1 / 2 : ℝ) ^ (k + 1)) * w ^ (k + 1) := by gcongr
              _ = M * (2 * w) ^ (k + 1) := by
                rw [one_div, inv_pow, div_inv_eq_mul, mul_assoc, ← mul_pow, mul_comm 2 w]
          have hs_g : Summable (fun k : ℕ => M * (2 * w) ^ (k + 1)) := by
            have := (summable_geometric_of_lt_one (by linarith : 0 ≤ 2 * w)
              (by linarith : 2 * w < 1)).mul_left (M * (2 * w))
            convert this using 1; ext k; rw [pow_succ']; ring
          calc ‖∑' k : ℕ, P θ t (k + 1) * (w : ℂ) ^ (k + 1)‖
              ≤ ∑' k : ℕ, ‖P θ t (k + 1) * (w : ℂ) ^ (k + 1)‖ := norm_tsum_le_tsum_norm (by
                exact hs_g.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_k)
            _ ≤ ∑' k : ℕ, M * (2 * w) ^ (k + 1) :=
                (hs_g.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_k).tsum_le_tsum hbd_k hs_g
            _ = M * (2 * w) * ∑' k : ℕ, (2 * w) ^ k := by
                have : (fun k : ℕ => M * (2 * w) ^ (k + 1)) =
                    fun k => (M * (2 * w)) * (2 * w) ^ k := by ext k; rw [pow_succ']; ring
                rw [this, tsum_mul_left]
            _ = M * (2 * w) / (1 - 2 * w) := by
                rw [tsum_geometric_of_lt_one (by linarith) (by linarith), div_eq_mul_inv]
        have hmono_w : M * (2 * w) / (1 - 2 * w) ≤
            M * (2 * (1 - (1 - r / δ) ^ ε⁻¹)) / (1 - 2 * (1 - (1 - r / δ) ^ ε⁻¹)) := by
          set w' := 1 - (1 - r / δ) ^ ε⁻¹
          have hden1 : 0 < 1 - 2 * w := by linarith
          have hden2 : 0 < 1 - 2 * w' := by linarith
          rw [div_le_div_iff₀ hden1 hden2]
          nlinarith
        calc dist (uExt t x) (P e₀ t₀ 0)
            ≤ dist (uExt t x) (P e₀ t 0) + dist (P e₀ t 0) (P e₀ t₀ 0) := dist_triangle _ _ _
          _ < M * (2 * (1 - (1 - r / δ) ^ ε⁻¹)) / (1 - 2 * (1 - (1 - r / δ) ^ ε⁻¹)) + η / 2 := by
              rw [dist_eq_norm]; exact add_lt_add_of_le_of_lt (hdiff.trans hmono_w) htd
          _ < η := by linarith
    · -- Continuity away from `ξ` via Weierstrass M-test (`continuousOn_tsum`).
      obtain ⟨hr₀, hθ₀⟩ := hunit hx_eq
      set r₀ := euclNorm (x₀ - ξ)
      set θ₀ := r₀⁻¹ • (x₀ - ξ)
      have hlt₀ := hlt_ray hx₀ hx_eq
      set w₀ := lensInv ε r₀ (rayDist R ξ θ₀)
      have hw₀_lt : w₀ < 1 := (lens_real_eq hε (rayDist_pos hR hξ) hr₀.le hlt₀).2.1
      set s₁ : ℝ := (1 + w₀) / 2
      set s₂ : ℝ := (1 + s₁) / 2
      have hs₁_lt : w₀ < s₁ := by dsimp [s₁]; linarith
      have hs₁_lt1 : s₁ < 1 := by dsimp [s₁]; linarith
      have hs₂_pos : 0 < s₂ := by dsimp [s₂, s₁]; linarith [(lens_real_eq hε (rayDist_pos hR hξ) hr₀.le hlt₀).1]
      have hs₂_lt : s₂ < 1 := by dsimp [s₂, s₁]; linarith
      have hs_ratio : s₁ / s₂ < 1 := (div_lt_one hs₂_pos).mpr (by dsimp [s₂]; linarith [hs₁_lt1])
      obtain ⟨M, hM0, hM⟩ := hP_bd J hJ hJI s₂ hs₂_pos hs₂_lt
      let θMap : Point → Point := fun x => (euclNorm (x - ξ))⁻¹ • (x - ξ)
      let wMap : Point → ℝ := fun x => lensInv ε (euclNorm (x - ξ)) (rayDist R ξ (θMap x))
      have hθ_cont : ContinuousAt θMap x₀ :=
        (((euclNorm_cont.comp (continuous_id.sub continuous_const)).continuousAt).inv₀ hr₀.ne').smul
          (continuous_id.sub continuous_const).continuousAt
      have hw_cont : ContinuousAt wMap x₀ := by
        have hrat : ContinuousAt (fun x : Point => euclNorm (x - ξ) / rayDist R ξ (θMap x)) x₀ :=
          (euclNorm_cont.comp (continuous_id.sub continuous_const)).continuousAt.div
            (rayDist_cont.continuousAt.comp hθ_cont) (rayDist_pos hR hξ).ne'
        have hpos_sub : 1 - r₀ / rayDist R ξ θ₀ ≠ 0 :=
          (sub_pos.mpr ((div_lt_one (rayDist_pos hR hξ)).mpr hlt₀)).ne'
        exact continuousAt_const.sub ((continuousAt_const.sub hrat).rpow_const (Or.inl hpos_sub))
      have hx_ne_ev : ∀ᶠ x in 𝓝 x₀, x ≠ ξ :=
        isOpen_ne.mem_nhds hx_eq
      have hw_ev : ∀ᶠ x in 𝓝 x₀, 0 ≤ wMap x ∧ wMap x ≤ s₁ := by
        have h1 : ∀ᶠ x in 𝓝 x₀, wMap x < s₁ := hw_cont.eventually (gt_mem_nhds hs₁_lt)
        have h2 : ∀ᶠ x in 𝓝 x₀, x ∈ openBallR R := (isOpen_openBallR R).mem_nhds hx₀
        filter_upwards [hx_ne_ev, h1, h2] with x hx hws hxB
        have hlt := hlt_ray hxB hx
        exact ⟨(lens_real_eq hε (rayDist_pos hR hξ) (hunit hx).1.le hlt).1, hws.le⟩
      obtain ⟨ρx, hρx, hx_sub⟩ := Metric.mem_nhds_iff.mp (hx_ne_ev.and (hw_ev.and ((isOpen_openBallR R).mem_nhds hx₀)))
      let S_nbhd : Set (ℝ × Point) := J ×ˢ Metric.closedBall x₀ (ρx / 2)
      have hS_sub : ∀ p ∈ S_nbhd, p.1 ∈ J ∧ p.2 ≠ ξ ∧ 0 ≤ wMap p.2 ∧ wMap p.2 ≤ s₁ ∧ p.2 ∈ openBallR R :=
        fun p hp =>
          let h := hx_sub (Metric.closedBall_subset_ball (by linarith) hp.2)
          ⟨hp.1, h.1, h.2.1.1, h.2.1.2, h.2.2⟩
      have hcont_S : ContinuousOn
          (fun p : ℝ × Point => ∑' n : ℕ, P (θMap p.2) p.1 n * (wMap p.2 : ℂ) ^ n) S_nbhd := by
        refine continuousOn_tsum (u := fun n : ℕ => M * (s₁ / s₂) ^ n) ?_
          ((summable_geometric_of_lt_one (div_nonneg (by dsimp [s₁]; linarith [(lens_real_eq hε (rayDist_pos hR hξ) hr₀.le hlt₀).1]) hs₂_pos.le) hs_ratio).mul_left M) ?_
        · intro n p hp
          obtain ⟨htJ, hxne, _, _, hxB⟩ := hS_sub p hp
          have hθp : ContinuousAt θMap p.2 :=
            (((euclNorm_cont.comp (continuous_id.sub continuous_const)).continuousAt).inv₀
              (hunit hxne).1.ne').smul (continuous_id.sub continuous_const).continuousAt
          have hwp : ContinuousAt wMap p.2 := by
            have hrat : ContinuousAt (fun x : Point => euclNorm (x - ξ) / rayDist R ξ (θMap x)) p.2 :=
              (euclNorm_cont.comp (continuous_id.sub continuous_const)).continuousAt.div
                (rayDist_cont.continuousAt.comp hθp) (rayDist_pos hR hξ).ne'
            have hpos_sub : 1 - euclNorm (p.2 - ξ) / rayDist R ξ (θMap p.2) ≠ 0 :=
              (sub_pos.mpr ((div_lt_one (rayDist_pos hR hξ)).mpr (hlt_ray hxB hxne))).ne'
            exact continuousAt_const.sub ((continuousAt_const.sub hrat).rpow_const (Or.inl hpos_sub))
          have hPp : ContinuousWithinAt (fun q : ℝ × Point => P (θMap q.2) q.1 n) S_nbhd p :=
            ContinuousWithinAt.comp
              (g := fun r : Point × ℝ => P r.1 r.2 n)
              (f := fun q : ℝ × Point => (θMap q.2, q.1))
              (t := {θ : Point | normSq θ = 1} ×ˢ I)
              (hP_cont n (θMap p.2, p.1) ⟨(hunit hxne).2, hJI htJ⟩)
              ((hθp.comp continuousAt_snd).prodMk continuousAt_fst).continuousWithinAt
              (fun q hq => ⟨(hunit (hS_sub q hq).2.1).2, hJI (hS_sub q hq).1⟩)
          exact hPp.mul ((Complex.continuous_ofReal.continuousAt.comp (hwp.comp continuousAt_snd)).pow n).continuousWithinAt
        · intro n p hp
          obtain ⟨htJ, hxne, hw0, hw1, _⟩ := hS_sub p hp
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw0]
          calc ‖P (θMap p.2) p.1 n‖ * wMap p.2 ^ n
              ≤ (M / s₂ ^ n) * s₁ ^ n :=
                mul_le_mul (hM (θMap p.2) (hunit hxne).2 p.1 htJ n)
                  (pow_le_pow_left₀ hw0 hw1 n) (pow_nonneg hw0 n) (by positivity)
            _ = M * (s₁ / s₂) ^ n := by rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
      have hnbhd : S_nbhd ∈ 𝓝 (t₀, x₀) := prod_mem_nhds hJ_nhds (Metric.closedBall_mem_nhds x₀ (half_pos hρx))
      have hev : Function.uncurry uExt =ᶠ[𝓝 (t₀, x₀)]
          (fun p : ℝ × Point => ∑' n : ℕ, P (θMap p.2) p.1 n * (wMap p.2 : ℂ) ^ n) := by
        filter_upwards [hnbhd] with p hp
        change (if p.2 = ξ then P e₀ p.1 0 else _) = _
        rw [ite_eq_right (hS_sub p hp).2.1]
      exact ((hcont_S.continuousAt hnbhd).congr hev.symm).continuousWithinAt
  · intro t ht θ hθ r hr hr_lt
    have hxne : ξ + r • θ ≠ ξ := by
      intro heq
      have h0 : r • θ = 0 := by
        have := congrArg (fun y => y - ξ) heq
        simpa using this
      have hn : normSq (r • θ) = 0 := by rw [h0]; simp [normSq]
      have hn' : normSq (r • θ) = r ^ 2 := by
        unfold normSq
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          show θ ⬝ᵥ θ = 1 from hθ, mul_one]; ring
      nlinarith
    have heucl : euclNorm ((ξ + r • θ) - ξ) = r := by
      have : (ξ + r • θ) - ξ = r • θ := by abel
      rw [this]; unfold euclNorm normSq
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        show θ ⬝ᵥ θ = 1 from hθ, mul_one, ← sq, sqrt_sq hr.le]
    have hdir : (euclNorm ((ξ + r • θ) - ξ))⁻¹ • ((ξ + r • θ) - ξ) = θ := by
      rw [heucl, show (ξ + r • θ) - ξ = r • θ by abel, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    obtain ⟨hw0, hw1, _⟩ := lens_real_eq hε (rayDist_pos hR hξ) hr.le hr_lt
    have hs := hterm_summable θ hθ {t} isCompact_singleton (singleton_subset_iff.mpr ht)
      (mem_singleton t) hw0 hw1
    have hval : uExt t (ξ + r • θ) = ∑' n : ℕ, P θ t n * (lensInv ε r (rayDist R ξ θ) : ℂ) ^ n := by
      dsimp only [uExt]
      rw [ite_eq_right hxne, hdir, heucl]
    rw [hval]; exact hs.hasSum

end Heat.Global.RayReach
