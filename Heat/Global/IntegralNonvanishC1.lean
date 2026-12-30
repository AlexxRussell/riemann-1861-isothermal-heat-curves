module

public import Heat.Global.IntegralNonvanish
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Literal `C¹` formulation of `prop:reach(3)` (`eq:int-24`): derives the
Lipschitz bounds `hc_lip` and `hc_lip_fin` directly from `ContDiffOn ℝ 1` on
compact convex exhausting subsets `K n ⊆ B_R(0)`, and provides the concrete
concentric Euclidean closed-ball exhaustion `exhaustBall R n` with the paper's
explicit weights `γ_j = 2^{-j} / (1 + M_j^2)`. -/

noncomputable section
namespace Heat.Global.IntegralNonvanish
open Real Set Filter MeasureTheory Heat.Flows Heat.Flows.RayReach Heat.Flows.Thermal
open Heat.Global.RayReach
open scoped Topology ENNReal

/-- Concentric closed Euclidean balls exhausting `openBallR R`. -/
def exhaustBall (R : ℝ) (n : ℕ) : Set Point :=
  {x : Point | euclNorm x ≤ R * (1 - 1 / ((n : ℝ) + 2))}

lemma exhaustBall_compact {R : ℝ} (hR : 0 < R) (n : ℕ) : IsCompact (exhaustBall R n) := by
  let r : ℝ := R * (1 - 1 / ((n : ℝ) + 2))
  have hr : 0 ≤ r := by
    dsimp [r]; have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hclosed : IsClosed (exhaustBall R n) := by
    have hcont : Continuous euclNorm := by
      unfold euclNorm normSq
      exact Real.continuous_sqrt.comp (by
        simp only [dotProduct, Fin.sum_univ_three]
        fun_prop)
    exact isClosed_le hcont continuous_const
  have hsub : exhaustBall R n ⊆ Metric.closedBall (0 : Point) r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
    rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
    have hns : normSq x ≤ r ^ 2 := by
      rw [← euclNorm_sq]; exact sq_le_sq' (by linarith [euclNorm_nonneg x]) hx
    simp only [normSq, dotProduct, Fin.sum_univ_three] at hns
    fin_cases i
    · change x 0 ^ 2 ≤ r ^ 2; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    · change x 1 ^ 2 ≤ r ^ 2; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    · change x 2 ^ 2 ≤ r ^ 2; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact (isCompact_closedBall (0 : Point) r).of_isClosed_subset hclosed hsub

lemma exhaustBall_sub {R : ℝ} (hR : 0 < R) (n : ℕ) : exhaustBall R n ⊆ openBallR R := by
  intro x hx
  change euclNorm x < R
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  calc euclNorm x ≤ R * (1 - 1 / ((n : ℝ) + 2)) := hx
    _ < R * 1 := by nlinarith
    _ = R := mul_one R

lemma exhaustBall_mono {R : ℝ} (hR : 0 < R) : Monotone (exhaustBall R) := by
  intro m n hmn x hx
  change euclNorm x ≤ R * (1 - 1 / ((n : ℝ) + 2))
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
  exact hx.trans (by nlinarith)

lemma exhaustBall_convex {R : ℝ} (n : ℕ) : Convex ℝ (exhaustBall R n) := by
  intro x hx y hy a b ha hb hab
  change euclNorm (a • x + b • y) ≤ R * (1 - 1 / ((n : ℝ) + 2))
  have htri : euclNorm (a • x + b • y) ≤ a * euclNorm x + b * euclNorm y := by
    have hnn : 0 ≤ a * euclNorm x + b * euclNorm y :=
      add_nonneg (mul_nonneg ha (euclNorm_nonneg x)) (mul_nonneg hb (euclNorm_nonneg y))
    rw [← sq_le_sq₀ (euclNorm_nonneg _) hnn, euclNorm_sq, add_sq,
      mul_pow, mul_pow, euclNorm_sq, euclNorm_sq]
    have hcs : x ⬝ᵥ y ≤ euclNorm x * euclNorm y := by
      have hsq : (x ⬝ᵥ y) ^ 2 ≤ normSq x * normSq y := by
        simp only [normSq, dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
          sq_nonneg (x 0 * y 2 - x 2 * y 0),
          sq_nonneg (x 1 * y 2 - x 2 * y 1)]
      have hm : (x ⬝ᵥ y) ^ 2 ≤ (euclNorm x * euclNorm y) ^ 2 := by
        rw [mul_pow, euclNorm_sq, euclNorm_sq]; exact hsq
      exact le_of_abs_le ((sq_le_sq.mp hm).trans_eq
        (abs_of_nonneg (mul_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _))))
    have heq : normSq (a • x + b • y) =
        a ^ 2 * normSq x + 2 * a * b * (x ⬝ᵥ y) + b ^ 2 * normSq y := by
      simp only [normSq, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [heq]; nlinarith [mul_nonneg ha hb]
  calc euclNorm (a • x + b • y)
      ≤ a * euclNorm x + b * euclNorm y := htri
    _ ≤ a * (R * (1 - 1 / ((n : ℝ) + 2))) + b * (R * (1 - 1 / ((n : ℝ) + 2))) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = R * (1 - 1 / ((n : ℝ) + 2)) := by rw [← add_mul, hab, one_mul]

lemma exhaustBall_nhds {R : ℝ} {x : Point} (hx : x ∈ openBallR R) :
    ∃ n : ℕ, exhaustBall R n ∈ 𝓝 x := by
  have hD : 0 < R - euclNorm x := sub_pos.mpr hx
  obtain ⟨n, hn⟩ := exists_nat_gt (R / (R - euclNorm x))
  refine ⟨n, ?_⟩
  have hlt : euclNorm x < R * (1 - 1 / ((n : ℝ) + 2)) := by
    have h1 : R / ((n : ℝ) + 2) < R - euclNorm x := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : R < (n : ℝ) * (R - euclNorm x) := (div_lt_iff₀ hD).mp hn
      nlinarith
    linarith [show R * (1 - 1 / ((n : ℝ) + 2)) = R - R / ((n : ℝ) + 2) by ring]
  have hcont : Continuous euclNorm := by
    unfold euclNorm normSq
    exact Real.continuous_sqrt.comp (by
      simp only [dotProduct, Fin.sum_univ_three]
      fun_prop)
  exact Filter.mem_of_superset ((isOpen_lt hcont continuous_const).mem_nhds hlt)
    (fun _ hy => le_of_lt hy)

/-- Lipschitz bound on any compact convex `K ⊆ openBallR R` for a `C¹` scalar. -/
private lemma c1_lip_on_compact_convex {R : ℝ} {f : Point → ℝ} {K : Set Point}
    (hf : ContDiffOn ℝ 1 f (openBallR R)) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hsub : K ⊆ openBallR R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ L * dist x y := by
  have hfd_cont : ContinuousOn (fderiv ℝ f) (openBallR R) :=
    hf.continuousOn_fderiv_of_isOpen (isOpen_openBallR R) le_rfl
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hfd_cont.mono hsub)
  refine ⟨max M 0, le_max_right _ _, fun x hx y hy => ?_⟩
  have hdiff : ∀ z ∈ K, DifferentiableWithinAt ℝ f K z := fun z hz =>
    (hf.differentiableOn one_ne_zero z (hsub hz)).mono hsub
  have hbound : ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ max M 0 := fun z hz =>
    (hM z hz).trans (le_max_left _ _)
  have hle := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hf.differentiableOn one_ne_zero |>.differentiableAt
      ((isOpen_openBallR R).mem_nhds (hsub hz)))
    hbound hy hx
  simpa only [Real.norm_eq_abs, dist_eq_norm] using hle

/-- Literal `C¹` statement of `prop:reach(3)` (`eq:int-24`): for any countable
family of `C¹` scalars `c : ℕ → Point → ℝ` on `B_R(0)` (`R > 0`) and any sequence
of compact convex exhausting sets `K n ⊆ B_R(0)` with `∀ x ∈ B_R(0), ∃ n, K n ∈ 𝓝 x`,
there exist explicit paper-form weights `γ_j = 2^{-j} / (1 + M_j^2)` such that
`T(x) = ∑' j, γ_j c_j(x)^2` satisfies
`(∀ x ∈ B_R(0), ∃ j, c_j(x) ≠ 0) ↔ ∀ n, ∫⁻_{K_n} T^{-3/2} < ⊤`. -/
theorem nonvanishing_iff_lintegral_lt_top_c1 {R : ℝ} (c : ℕ → Point → ℝ)
    (K : ℕ → Set Point)
    (hK_compact : ∀ n, IsCompact (K n))
    (hK_convex : ∀ n, Convex ℝ (K n))
    (hK_sub : ∀ n, K n ⊆ openBallR R)
    (hK_mono : Monotone K)
    (hK_exh : ∀ x ∈ openBallR R, ∃ n, K n ∈ 𝓝 x)
    (hc : ∀ j, ContDiffOn ℝ 1 (c j) (openBallR R)) :
    ∃ (B D γ : ℕ → ℝ),
      (∀ j, 0 ≤ B j) ∧
      (∀ j, 0 ≤ D j) ∧
      (∀ j, γ j = (2 : ℝ)⁻¹ ^ j / (1 + B j ^ 2 + D j ^ 2)) ∧
      (∀ j, ∀ x ∈ K j, |c j x| ≤ B j ∧ ‖fderiv ℝ (c j) x‖ ≤ D j) ∧
      let T : Point → ℝ := fun x => ∑' j : ℕ, γ j * c j x ^ 2
      ((∀ x ∈ openBallR R, ∃ j, c j x ≠ 0) ↔
        ∀ n : ℕ, ∫⁻ x in K n, (ENNReal.ofReal (T x)) ^ (-(3 / 2 : ℝ)) < ⊤) := by
  have hB_ex (j : ℕ) : ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ K j, |c j x| ≤ b := by
    obtain ⟨b, hb⟩ := (hK_compact j).exists_bound_of_continuousOn
      ((hc j).continuousOn.mono (hK_sub j))
    exact ⟨max b 0, le_max_right _ _, fun x hx => by
      have h1 := hb x hx
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)⟩
  have hD_ex (j : ℕ) : ∃ d : ℝ, 0 ≤ d ∧ ∀ x ∈ K j, ‖fderiv ℝ (c j) x‖ ≤ d := by
    obtain ⟨d, hd⟩ := (hK_compact j).exists_bound_of_continuousOn
      (((hc j).continuousOn_fderiv_of_isOpen (isOpen_openBallR R) le_rfl).mono (hK_sub j))
    exact ⟨max d 0, le_max_right _ _, fun x hx => (hd x hx).trans (le_max_left _ _)⟩
  choose B hB_nn hB_bd using hB_ex
  choose D hD_nn hD_bd using hD_ex
  let γ : ℕ → ℝ := fun j => (2 : ℝ)⁻¹ ^ j / (1 + B j ^ 2 + D j ^ 2)
  refine ⟨B, D, γ, hB_nn, hD_nn, fun _ => rfl, fun j x hx => ⟨hB_bd j x hx, hD_bd j x hx⟩, ?_⟩
  refine nonvanishing_iff_lintegral_lt_top c K γ D hK_compact hK_sub hK_mono hK_exh
    (fun j => div_pos (by positivity) (by positivity))
    (fun j => (hc j).continuousOn) ?_ ?_ ?_
  · intro j x hx y hy
    have hle := (hK_convex j).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hc j).differentiableOn one_ne_zero |>.differentiableAt
        ((isOpen_openBallR R).mem_nhds (hK_sub j hz)))
      (hD_bd j) hy hx
    simpa only [Real.norm_eq_abs, dist_eq_norm] using hle
  · intro j n
    exact c1_lip_on_compact_convex (hc j) (hK_compact n) (hK_convex n) (hK_sub n)
  · intro j x hx
    have hcx : c j x ^ 2 ≤ B j ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (c j x), hB_nn j]) (hB_bd j x hx)
    have hpos : 0 < 1 + B j ^ 2 + D j ^ 2 := by positivity
    dsimp [γ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    calc (2 : ℝ)⁻¹ ^ j * (c j x ^ 2 + D j ^ 2)
        ≤ (2 : ℝ)⁻¹ ^ j * (B j ^ 2 + D j ^ 2) := by gcongr
      _ ≤ (2 : ℝ)⁻¹ ^ j * (1 + B j ^ 2 + D j ^ 2) := by gcongr; linarith

/-- Specialization of `nonvanishing_iff_lintegral_lt_top_c1` to the concentric
Euclidean closed-ball exhaustion `exhaustBall R n` of `openBallR R`. -/
theorem nonvanishing_iff_lintegral_lt_top_ball {R : ℝ} (hR : 0 < R) (c : ℕ → Point → ℝ)
    (hc : ∀ j, ContDiffOn ℝ 1 (c j) (openBallR R)) :
    ∃ (B D γ : ℕ → ℝ),
      (∀ j, 0 ≤ B j) ∧
      (∀ j, 0 ≤ D j) ∧
      (∀ j, γ j = (2 : ℝ)⁻¹ ^ j / (1 + B j ^ 2 + D j ^ 2)) ∧
      (∀ j, ∀ x ∈ exhaustBall R j, |c j x| ≤ B j ∧ ‖fderiv ℝ (c j) x‖ ≤ D j) ∧
      let T : Point → ℝ := fun x => ∑' j : ℕ, γ j * c j x ^ 2
      ((∀ x ∈ openBallR R, ∃ j, c j x ≠ 0) ↔
        ∀ n : ℕ, ∫⁻ x in exhaustBall R n, (ENNReal.ofReal (T x)) ^ (-(3 / 2 : ℝ)) < ⊤) :=
  nonvanishing_iff_lintegral_lt_top_c1 c (exhaustBall R)
    (exhaustBall_compact hR) exhaustBall_convex (exhaustBall_sub hR) (exhaustBall_mono hR)
    (fun _ hx => exhaustBall_nhds hx) hc

end Heat.Global.IntegralNonvanish
