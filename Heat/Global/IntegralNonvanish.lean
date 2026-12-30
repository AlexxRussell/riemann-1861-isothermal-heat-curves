module

public import Heat.Global.RayReachComplex
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

/-! Integral nonvanishing criterion (`prop:reach(3)`, `eq:int-24`): a countable
family of `C¹` scalars `{c_j}` on `B_R(0)` has no common zero in `B_R(0)` iff
`∫_{K_n} T^{-3/2} dX < ∞` on every exhausting compact set `K_n`, formulated in
`ENNReal` so `0^{-3/2} = ⊤` with no junk-value loophole. -/

noncomputable section
namespace Heat.Global.IntegralNonvanish
open Real Set Filter MeasureTheory Heat.Flows Heat.Flows.RayReach Heat.Flows.Thermal
open Heat.Global.RayReach
open scoped Topology ENNReal

private lemma ennreal_rpow_le_of_nonpos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {z : ℝ} (hz : z ≤ 0) :
    (ENNReal.ofReal b) ^ z ≤ (ENNReal.ofReal a) ^ z := by
  rw [ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos (ha.trans_le hab)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ha hab hz)

/-- Cube-difference shell volume in `ℝ³` (`Point = Fin 3 → ℝ`, sup norm):
`volume (closedBall x₀ r₂ \ closedBall x₀ r₁) = (2 r₂)^3 - (2 r₁)^3` for `0 ≤ r₁ ≤ r₂`. -/
private lemma volume_shell_3d (x₀ : Point) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    volume (Metric.closedBall x₀ r₂ \ Metric.closedBall x₀ r₁) =
      ENNReal.ofReal ((2 * r₂) ^ 3 - (2 * r₁) ^ 3) := by
  have hsub : Metric.closedBall x₀ r₁ ⊆ Metric.closedBall x₀ r₂ :=
    Metric.closedBall_subset_closedBall hle
  have hvol (r : ℝ) (hr : 0 ≤ r) :
      volume (Metric.closedBall x₀ r) = ENNReal.ofReal ((2 * r) ^ 3) := by
    have heq : Metric.closedBall x₀ r = Set.pi Set.univ fun i : Fin 3 => Set.Icc (x₀ i - r) (x₀ i + r) := by
      ext y
      simp only [Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq, Set.mem_pi, mem_univ,
        forall_true_left, mem_Icc, abs_sub_le_iff]
      constructor <;> intro h i <;> constructor <;> linarith [h i]
    rw [heq, show (volume : Measure Point) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) from rfl,
      Measure.pi_pi]
    simp only [Real.volume_Icc, add_sub_sub_cancel, Fin.prod_univ_three]
    have h2r : 0 ≤ r + r := by linarith
    rw [← ENNReal.ofReal_mul h2r, ← ENNReal.ofReal_mul (mul_nonneg h2r h2r)]
    congr 1; ring
  have hfin : volume (Metric.closedBall x₀ r₁) ≠ ⊤ := by
    rw [hvol r₁ hr₁]; exact ENNReal.ofReal_ne_top
  rw [measure_sdiff hsub (MeasurableSet.nullMeasurableSet (s := Metric.closedBall x₀ r₁)
      measurableSet_closedBall) hfin,
    hvol r₂ (hr₁.trans hle), hvol r₁ hr₁, ← ENNReal.ofReal_sub _ (by positivity)]

/-- In `ℝ³`, `∫⁻_{closedBall x₀ ε} (normSq (x - x₀))^{-3/2} = ⊤` for every `ε > 0`. -/
lemma lintegral_inv_cube_top (x₀ : Point) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x in Metric.closedBall x₀ ε,
      (ENNReal.ofReal (normSq (x - x₀))) ^ (-(3 / 2 : ℝ)) = ⊤ := by
  let S : ℕ → Set Point := fun k =>
    Metric.closedBall x₀ (ε / 2 ^ k) \ Metric.closedBall x₀ (ε / 2 ^ (k + 1))
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hx hy => ?_
      have h1 : ε / 2 ^ j ≤ ε / 2 ^ (i + 1) := by
        apply div_le_div_of_nonneg_left hε.le (by positivity)
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt
      exact hx.2 (Metric.closedBall_subset_closedBall h1 hy.1)
    · refine Set.disjoint_left.mpr fun x hx hy => ?_
      have h1 : ε / 2 ^ i ≤ ε / 2 ^ (j + 1) := by
        apply div_le_div_of_nonneg_left hε.le (by positivity)
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hgt
      exact hy.2 (Metric.closedBall_subset_closedBall h1 hx.1)
  have hsub : ⋃ k : ℕ, S k ⊆ Metric.closedBall x₀ ε :=
    iUnion_subset fun k => sdiff_subset.trans (Metric.closedBall_subset_closedBall
      (div_le_self hε.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))))
  have hmeas (k : ℕ) : MeasurableSet (S k) :=
    measurableSet_closedBall.inter measurableSet_closedBall.compl
  have hshell (k : ℕ) :
      ENNReal.ofReal (7 * (3 : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        ∫⁻ x in S k, (ENNReal.ofReal (normSq (x - x₀))) ^ (-(3 / 2 : ℝ)) := by
    let r := ε / 2 ^ k
    have hr : 0 < r := div_pos hε (by positivity)
    have hlow (x : Point) (hx : x ∈ S k) :
        ENNReal.ofReal ((3 * r ^ 2) ^ (-(3 / 2 : ℝ))) ≤
          (ENNReal.ofReal (normSq (x - x₀))) ^ (-(3 / 2 : ℝ)) := by
      have hcoord (i : Fin 3) : |x i - x₀ i| ≤ r := by
        have h1 : dist (x i) (x₀ i) ≤ r := (dist_le_pi_dist x x₀ i).trans (Metric.mem_closedBall.mp hx.1)
        rwa [Real.dist_eq] at h1
      have hns : normSq (x - x₀) ≤ 3 * r ^ 2 := by
        simp only [normSq, dotProduct, Pi.sub_apply, Fin.sum_univ_three]
        have h0 : (x 0 - x₀ 0) ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x 0 - x₀ 0)]) (hcoord 0)
        have h1 : (x 1 - x₀ 1) ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x 1 - x₀ 1)]) (hcoord 1)
        have h2 : (x 2 - x₀ 2) ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x 2 - x₀ 2)]) (hcoord 2)
        nlinarith
      have hpos : 0 < normSq (x - x₀) := by
        have hnot : r / 2 < dist x x₀ := by
          have := not_le.mp (show ¬ dist x x₀ ≤ ε / 2 ^ (k + 1) from hx.2)
          convert this using 1; dsimp [r]; rw [pow_succ]; ring
        have hns_pos : 0 < euclNorm (x - x₀) := by
          by_contra h0
          push Not at h0
          have heq0 : euclNorm (x - x₀) = 0 := le_antisymm h0 (euclNorm_nonneg _)
          have hsq0 : normSq (x - x₀) = 0 := by rw [← euclNorm_sq, heq0]; norm_num
          have hsq_sum : (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 + (x 2 - x₀ 2) ^ 2 = 0 := by
            have := hsq0
            simp only [normSq, dotProduct, Pi.sub_apply, Fin.sum_univ_three] at this
            nlinarith
          have hxc : x = x₀ := by
            funext i
            have hi : (x i - x₀ i) ^ 2 = 0 := by
              fin_cases i
              · change (x 0 - x₀ 0) ^ 2 = 0
                nlinarith [sq_nonneg (x 0 - x₀ 0), sq_nonneg (x 1 - x₀ 1), sq_nonneg (x 2 - x₀ 2)]
              · change (x 1 - x₀ 1) ^ 2 = 0
                nlinarith [sq_nonneg (x 0 - x₀ 0), sq_nonneg (x 1 - x₀ 1), sq_nonneg (x 2 - x₀ 2)]
              · change (x 2 - x₀ 2) ^ 2 = 0
                nlinarith [sq_nonneg (x 0 - x₀ 0), sq_nonneg (x 1 - x₀ 1), sq_nonneg (x 2 - x₀ 2)]
            linarith [sq_eq_zero_iff.mp hi]
          subst hxc; rw [dist_self] at hnot; linarith
        rw [← euclNorm_sq]; positivity
      rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
      exact ennreal_rpow_le_of_nonpos hpos hns (by norm_num)
    have hvol : volume (S k) = ENNReal.ofReal (7 * r ^ 3) := by
      have hle : ε / 2 ^ (k + 1) ≤ r := by
        dsimp [r]; rw [pow_succ]
        exact div_le_div_of_nonneg_left hε.le (by positivity)
          (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k])
      rw [show S k = Metric.closedBall x₀ r \ Metric.closedBall x₀ (ε / 2 ^ (k + 1)) from rfl,
        volume_shell_3d x₀ (by positivity) hle]
      congr 1
      have : ε / 2 ^ (k + 1) = r / 2 := by dsimp [r]; rw [pow_succ]; ring
      rw [this]; ring
    calc ENNReal.ofReal (7 * (3 : ℝ) ^ (-(3 / 2 : ℝ)))
        = ENNReal.ofReal ((3 * r ^ 2) ^ (-(3 / 2 : ℝ)) * (7 * r ^ 3)) := by
          congr 1
          rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg r),
            ← rpow_natCast r 2, ← rpow_mul hr.le]
          have he : ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = (-3 : ℝ) := by norm_num
          rw [he]
          have hr3 : r ^ (-3 : ℝ) * r ^ 3 = 1 := by
            rw [← rpow_natCast r 3, ← rpow_add hr]; norm_num
          calc 7 * (3 : ℝ) ^ (-(3 / 2 : ℝ))
              = 7 * (3 : ℝ) ^ (-(3 / 2 : ℝ)) * (r ^ (-3 : ℝ) * r ^ 3) := by rw [hr3, mul_one]
            _ = (3 : ℝ) ^ (-(3 / 2 : ℝ)) * r ^ (-3 : ℝ) * (7 * r ^ 3) := by ring
      _ = ENNReal.ofReal ((3 * r ^ 2) ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal (7 * r ^ 3) :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal ((3 * r ^ 2) ^ (-(3 / 2 : ℝ))) * volume (S k) := by rw [hvol]
      _ = ∫⁻ _ in S k, ENNReal.ofReal ((3 * r ^ 2) ^ (-(3 / 2 : ℝ))) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S k, (ENNReal.ofReal (normSq (x - x₀))) ^ (-(3 / 2 : ℝ)) :=
          setLIntegral_mono' (hmeas k) hlow
  have htop : (⊤ : ℝ≥0∞) ≤
      ∑' k : ℕ, ∫⁻ x in S k, (ENNReal.ofReal (normSq (x - x₀))) ^ (-(3 / 2 : ℝ)) := by
    have hcpos : (0 : ℝ≥0∞) < ENNReal.ofReal (7 * (3 : ℝ) ^ (-(3 / 2 : ℝ))) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    calc (⊤ : ℝ≥0∞)
        = ∑' _ : ℕ, ENNReal.ofReal (7 * (3 : ℝ) ^ (-(3 / 2 : ℝ))) := by
          rw [ENNReal.tsum_const_eq_top_of_ne_zero hcpos.ne']
      _ ≤ ∑' k : ℕ, ∫⁻ x in S k, (ENNReal.ofReal (normSq (x - x₀))) ^ (-(3 / 2 : ℝ)) :=
          tsum_le_tsum hshell
  refine eq_top_iff.mpr (htop.trans ?_)
  rw [← lintegral_iUnion hmeas hdisj]
  exact lintegral_mono_set hsub

/-- `prop:reach(3)` (`eq:int-24`): given a countable family of `C¹` scalars
`c : ℕ → Point → ℝ` on `B_R(0)`, exhausting compact sets `K : ℕ → Set Point`,
and positive weights `γ : ℕ → ℝ` with `γ_j * (c_j(x)^2 + B_j^2) ≤ 2^{-j}`
on `K_j` (in particular the paper's `γ_j = 2^{-j} / (1 + ‖c_j‖_{C¹(K_j)}^2)`),
the weighted sum `T(x) = ∑' j, γ_j c_j(x)^2` satisfies
`∀ x ∈ B_R(0), ∃ j, c_j(x) ≠ 0` iff `∫_{K_n} T^{-3/2} dX < ∞` for all `n`. -/
theorem nonvanishing_iff_lintegral_lt_top {R : ℝ} (c : ℕ → Point → ℝ)
    (K : ℕ → Set Point) (γ : ℕ → ℝ) (B : ℕ → ℝ)
    (hK_compact : ∀ n, IsCompact (K n))
    (hK_sub : ∀ n, K n ⊆ openBallR R)
    (hK_mono : Monotone K)
    (hK_exh : ∀ x ∈ openBallR R, ∃ n, K n ∈ 𝓝 x)
    (hγ_pos : ∀ j, 0 < γ j)
    (hc_cont : ∀ j, ContinuousOn (c j) (openBallR R))
    (hc_lip : ∀ j, ∀ x ∈ K j, ∀ y ∈ K j, |c j x - c j y| ≤ B j * dist x y)
    (hc_lip_fin : ∀ j n, ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K n, ∀ y ∈ K n, |c j x - c j y| ≤ L * dist x y)
    (hγ_bound : ∀ j, ∀ x ∈ K j, γ j * (c j x ^ 2 + B j ^ 2) ≤ (2 : ℝ)⁻¹ ^ j) :
    let T : Point → ℝ := fun x => ∑' j : ℕ, γ j * c j x ^ 2
    (∀ x ∈ openBallR R, ∃ j, c j x ≠ 0) ↔
      ∀ n : ℕ, ∫⁻ x in K n, (ENNReal.ofReal (T x)) ^ (-(3 / 2 : ℝ)) < ⊤ := by
  intro T
  have hsum_on (n : ℕ) (x : Point) (hx : x ∈ K n) : Summable (fun j : ℕ => γ j * c j x ^ 2) := by
    have hgeom : Summable (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_norm_bounded_eventually hgeom ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop n] with j hj
    have hb := hγ_bound j x (hK_mono hj hx)
    rw [Real.norm_of_nonneg (mul_nonneg (hγ_pos j).le (sq_nonneg _))]
    nlinarith [sq_nonneg (B j), hγ_pos j]
  have hT_cont (n : ℕ) : ContinuousOn T (K n) := by
    have htail_cont : ContinuousOn (fun x => ∑' k : ℕ, γ (k + n) * c (k + n) x ^ 2) (K n) := by
      refine continuousOn_tsum (u := fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + n))
        (fun k => continuousOn_const.mul (((hc_cont (k + n)).mono (hK_sub n)).pow 2))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (add_left_injective n))
        (fun k x hx => ?_)
      have hb := hγ_bound (k + n) x (hK_mono (Nat.le_add_left n k) hx)
      rw [Real.norm_of_nonneg (mul_nonneg (hγ_pos (k + n)).le (sq_nonneg _))]
      nlinarith [sq_nonneg (B (k + n)), hγ_pos (k + n)]
    have hhead_cont : ContinuousOn (fun x => ∑ j ∈ Finset.range n, γ j * c j x ^ 2) (K n) := by
      have aux (m : ℕ) : ContinuousOn (fun x => ∑ j ∈ Finset.range m, γ j * c j x ^ 2) (K n) := by
        induction m with
        | zero => simp [continuousOn_const]
        | succ m ih =>
          have hm : ContinuousOn (fun x => γ m * c m x ^ 2) (K n) :=
            continuousOn_const.mul (((hc_cont m).mono (hK_sub n)).pow 2)
          exact (ih.add hm).congr fun x _ => by
            simp only [Finset.sum_range_succ, Pi.add_apply]
      exact aux n
    refine (hhead_cont.add htail_cont).congr fun x hx => ?_
    change T x = (∑ j ∈ Finset.range n, γ j * c j x ^ 2) +
      ∑' k : ℕ, γ (k + n) * c (k + n) x ^ 2
    exact ((hsum_on n x hx).sum_add_tsum_nat_add n).symm
  constructor
  · intro hnv n
    have hTpos (x : Point) (hx : x ∈ K n) : 0 < T x := by
      obtain ⟨j, hj⟩ := hnv x (hK_sub n hx)
      have hterm : 0 < γ j * c j x ^ 2 := mul_pos (hγ_pos j) (sq_pos_of_ne_zero hj)
      exact hterm.trans_le ((hsum_on n x hx).le_tsum j fun k _ =>
        mul_nonneg (hγ_pos k).le (sq_nonneg _))
    by_cases hempty : (K n).Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := (hK_compact n).exists_isMinOn hempty (hT_cont n)
      have hm_pos : 0 < T x₀ := hTpos x₀ hx₀
      have hfin : volume (K n) < ⊤ := (hK_compact n).measure_lt_top
      calc ∫⁻ x in K n, (ENNReal.ofReal (T x)) ^ (-(3 / 2 : ℝ))
          ≤ ∫⁻ _ in K n, (ENNReal.ofReal (T x₀)) ^ (-(3 / 2 : ℝ)) :=
            setLIntegral_mono' (hK_compact n).measurableSet fun x hx =>
              ennreal_rpow_le_of_nonpos hm_pos (hmin hx) (by norm_num)
        _ = (ENNReal.ofReal (T x₀)) ^ (-(3 / 2 : ℝ)) * volume (K n) := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top
            (by rw [ENNReal.ofReal_rpow_of_pos hm_pos]; exact ENNReal.ofReal_lt_top) hfin
    · rw [Set.not_nonempty_iff_eq_empty.mp hempty, setLIntegral_empty]
      exact ENNReal.zero_lt_top
  · intro hint x₀ hx₀
    by_contra hzero
    push Not at hzero
    have hD : 0 < R - euclNorm x₀ := sub_pos.mpr hx₀
    let ε : ℝ := (R - euclNorm x₀) / 4
    have hε : 0 < ε := by positivity
    obtain ⟨n, hn_nhds⟩ := hK_exh x₀ hx₀
    choose L _ hL_lip using fun j => hc_lip_fin j n
    exact absurd (hint n) (by
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hn_nhds
      let ρ := min ε (δ / 2)
      have hρ : 0 < ρ := lt_min hε (by linarith)
      have hρsub : Metric.closedBall x₀ ρ ⊆ K n :=
        (Metric.closedBall_subset_ball (show ρ < δ by linarith [min_le_right ε (δ / 2)])).trans hδsub
      have htail_bound (x : Point) (hx : x ∈ Metric.closedBall x₀ ρ) :
          T x ≤ ((∑ j ∈ Finset.range n, γ j * L j ^ 2) + 2) * normSq (x - x₀) := by
        have hxn : x ∈ K n := hρsub hx
        have hx0n : x₀ ∈ K n := hρsub (Metric.mem_closedBall_self hρ.le)
        have hdist_sq : dist x x₀ ^ 2 ≤ normSq (x - x₀) := by
          have hd_le (i : Fin 3) : |x i - x₀ i| ^ 2 ≤ normSq (x - x₀) := by
            simp only [normSq, dotProduct, Pi.sub_apply, Fin.sum_univ_three, sq_abs]
            fin_cases i
            · change (x 0 - x₀ 0) ^ 2 ≤ _
              nlinarith [sq_nonneg (x 0 - x₀ 0), sq_nonneg (x 1 - x₀ 1), sq_nonneg (x 2 - x₀ 2)]
            · change (x 1 - x₀ 1) ^ 2 ≤ _
              nlinarith [sq_nonneg (x 0 - x₀ 0), sq_nonneg (x 1 - x₀ 1), sq_nonneg (x 2 - x₀ 2)]
            · change (x 2 - x₀ 2) ^ 2 ≤ _
              nlinarith [sq_nonneg (x 0 - x₀ 0), sq_nonneg (x 1 - x₀ 1), sq_nonneg (x 2 - x₀ 2)]
          have hpi : dist x x₀ ≤ euclNorm (x - x₀) := by
            refine (dist_pi_le_iff (euclNorm_nonneg _)).mpr fun i => ?_
            rw [Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) (euclNorm_nonneg _), euclNorm_sq]
            exact hd_le i
          rw [← euclNorm_sq]
          exact sq_le_sq' (by linarith [dist_nonneg (x := x) (y := x₀)]) hpi
        have htail_le : ∑' k : ℕ, γ (k + n) * c (k + n) x ^ 2 ≤ 2 * normSq (x - x₀) := by
          have hle_k (k : ℕ) :
              γ (k + n) * c (k + n) x ^ 2 ≤ (2 : ℝ)⁻¹ ^ k * normSq (x - x₀) := by
            have hxj := hK_mono (Nat.le_add_left n k) hxn
            have hx0j := hK_mono (Nat.le_add_left n k) hx0n
            have hlip := hc_lip (k + n) x hxj x₀ hx0j
            rw [hzero (k + n), sub_zero] at hlip
            have hsq : c (k + n) x ^ 2 ≤ B (k + n) ^ 2 * normSq (x - x₀) := by
              have h1 : c (k + n) x ^ 2 ≤ (B (k + n) * dist x x₀) ^ 2 := by
                rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (c (k + n) x)]) hlip
              rw [mul_pow] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left hdist_sq (sq_nonneg _))
            have hgb := hγ_bound (k + n) x hxj
            have hB2 : γ (k + n) * B (k + n) ^ 2 ≤ (2 : ℝ)⁻¹ ^ k := by
              have h1 : γ (k + n) * B (k + n) ^ 2 ≤ (2 : ℝ)⁻¹ ^ (k + n) := by
                nlinarith [sq_nonneg (c (k + n) x), hγ_pos (k + n)]
              exact h1.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k n))
            calc γ (k + n) * c (k + n) x ^ 2
                ≤ γ (k + n) * (B (k + n) ^ 2 * normSq (x - x₀)) :=
                  mul_le_mul_of_nonneg_left hsq (hγ_pos (k + n)).le
              _ = (γ (k + n) * B (k + n) ^ 2) * normSq (x - x₀) := by ring
              _ ≤ (2 : ℝ)⁻¹ ^ k * normSq (x - x₀) :=
                  mul_le_mul_of_nonneg_right hB2 (normSq_nonneg _)
          have hs_lhs : Summable (fun k : ℕ => γ (k + n) * c (k + n) x ^ 2) :=
            (hsum_on n x hxn).comp_injective (add_left_injective n)
          have hs_rhs : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ k * normSq (x - x₀)) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
          calc ∑' k : ℕ, γ (k + n) * c (k + n) x ^ 2
              ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * normSq (x - x₀) := hs_lhs.tsum_le_tsum hle_k hs_rhs
            _ = (∑' k : ℕ, (2 : ℝ)⁻¹ ^ k) * normSq (x - x₀) := tsum_mul_right
            _ = 2 * normSq (x - x₀) := by
                rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        have hhead_le :
            ∑ j ∈ Finset.range n, γ j * c j x ^ 2 ≤
              (∑ j ∈ Finset.range n, γ j * L j ^ 2) * normSq (x - x₀) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => ?_
          have hlip := hL_lip j x hxn x₀ hx0n
          rw [hzero j, sub_zero] at hlip
          have hsq : c j x ^ 2 ≤ L j ^ 2 * normSq (x - x₀) := by
            have h1 : c j x ^ 2 ≤ (L j * dist x x₀) ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (c j x)]) hlip
            rw [mul_pow] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left hdist_sq (sq_nonneg _))
          calc γ j * c j x ^ 2
              ≤ γ j * (L j ^ 2 * normSq (x - x₀)) := mul_le_mul_of_nonneg_left hsq (hγ_pos j).le
            _ = γ j * L j ^ 2 * normSq (x - x₀) := by ring
        calc T x = (∑ j ∈ Finset.range n, γ j * c j x ^ 2) +
                ∑' k : ℕ, γ (k + n) * c (k + n) x ^ 2 :=
              ((hsum_on n x hxn).sum_add_tsum_nat_add n).symm
          _ ≤ (∑ j ∈ Finset.range n, γ j * L j ^ 2) * normSq (x - x₀) + 2 * normSq (x - x₀) :=
              add_le_add hhead_le htail_le
          _ = ((∑ j ∈ Finset.range n, γ j * L j ^ 2) + 2) * normSq (x - x₀) := by ring
      let C : ℝ := (∑ j ∈ Finset.range n, γ j * L j ^ 2) + 2
      have hC_pos : 0 < C := by
        have : 0 ≤ ∑ j ∈ Finset.range n, γ j * L j ^ 2 :=
          Finset.sum_nonneg fun j _ => mul_nonneg (hγ_pos j).le (sq_nonneg _)
        linarith
      have hmul_top :
          (ENNReal.ofReal C) ^ (-(3 / 2 : ℝ)) *
            ∫⁻ x in Metric.closedBall x₀ ρ, (ENNReal.ofReal (normSq (x - x₀))) ^ (-(3 / 2 : ℝ)) = ⊤ := by
        rw [lintegral_inv_cube_top x₀ hρ, ENNReal.mul_top]
        rw [ENNReal.ofReal_rpow_of_pos hC_pos]
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hle_int :
          (ENNReal.ofReal C) ^ (-(3 / 2 : ℝ)) *
            ∫⁻ x in Metric.closedBall x₀ ρ, (ENNReal.ofReal (normSq (x - x₀))) ^ (-(3 / 2 : ℝ)) ≤
          ∫⁻ x in K n, (ENNReal.ofReal (T x)) ^ (-(3 / 2 : ℝ)) := by
        calc (ENNReal.ofReal C) ^ (-(3 / 2 : ℝ)) *
              ∫⁻ x in Metric.closedBall x₀ ρ, (ENNReal.ofReal (normSq (x - x₀))) ^ (-(3 / 2 : ℝ))
            = ∫⁻ x in Metric.closedBall x₀ ρ,
                (ENNReal.ofReal C) ^ (-(3 / 2 : ℝ)) *
                  (ENNReal.ofReal (normSq (x - x₀))) ^ (-(3 / 2 : ℝ)) := by
                rw [lintegral_const_mul' _ _ (by
                  rw [ENNReal.ofReal_rpow_of_pos hC_pos]; exact ENNReal.ofReal_ne_top)]
          _ = ∫⁻ x in Metric.closedBall x₀ ρ,
                (ENNReal.ofReal (C * normSq (x - x₀))) ^ (-(3 / 2 : ℝ)) := by
                congr 1; ext x
                by_cases hns0 : normSq (x - x₀) = 0
                · rw [hns0, mul_zero, ENNReal.ofReal_zero,
                    ENNReal.zero_rpow_of_neg (by norm_num), ENNReal.mul_top]
                  rw [ENNReal.ofReal_rpow_of_pos hC_pos]
                  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
                · have hnp : 0 < normSq (x - x₀) := lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hns0)
                  rw [ENNReal.ofReal_rpow_of_pos hC_pos, ENNReal.ofReal_rpow_of_pos hnp,
                    ENNReal.ofReal_rpow_of_pos (mul_pos hC_pos hnp),
                    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hC_pos.le hnp.le]
          _ ≤ ∫⁻ x in Metric.closedBall x₀ ρ, (ENNReal.ofReal (T x)) ^ (-(3 / 2 : ℝ)) := by
                refine setLIntegral_mono' measurableSet_closedBall fun x hx => ?_
                by_cases hT0 : T x = 0
                · rw [hT0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num)]
                  exact le_top
                · have hTp : 0 < T x := lt_of_le_of_ne (tsum_nonneg fun j =>
                    mul_nonneg (hγ_pos j).le (sq_nonneg _)) (Ne.symm hT0)
                  exact ennreal_rpow_le_of_nonpos hTp (htail_bound x hx) (by norm_num)
          _ ≤ ∫⁻ x in K n, (ENNReal.ofReal (T x)) ^ (-(3 / 2 : ℝ)) := lintegral_mono_set hρsub
      exact not_lt_of_ge (hmul_top ▸ hle_int))

end Heat.Global.IntegralNonvanish
