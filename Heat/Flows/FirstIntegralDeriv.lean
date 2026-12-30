module

public import Heat.Flows.FirstIntegralSeries

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real BigOperators Finset Filter Set Matrix
open scoped Topology ContDiff

namespace FirstIntegral

private lemma summable_dx_of_lt {b : ℕ → ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hb : ∀ m n, |b m n| ≤ (2 : ℝ) ^ m * (2 * C) ^ n) {x y : ℝ}
    (hx : 2 * x < 1) (hx0 : 0 ≤ x) (hy : 2 * C * y < 1) (hy0 : 0 ≤ y) :
    Summable (fun ab : ℕ × ℕ => (ab.1 + 1 : ℝ) * |b (ab.1 + 1) ab.2| * x ^ ab.1 * y ^ ab.2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ab => ?_)
    (((summable_succ_mul_pow (by positivity : 0 ≤ 2 * x) hx).mul_of_nonneg
      (summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * C * y) hy)
      (fun _ => by positivity) (fun _ => by positivity)).mul_left 2)
  calc (ab.1 + 1 : ℝ) * |b (ab.1 + 1) ab.2| * x ^ ab.1 * y ^ ab.2
      ≤ (ab.1 + 1 : ℝ) * ((2 : ℝ) ^ (ab.1 + 1) * (2 * C) ^ ab.2) * x ^ ab.1 * y ^ ab.2 := by
        gcongr; exact hb _ _
    _ = 2 * (((ab.1 + 1 : ℝ) * (2 * x) ^ ab.1) * (2 * C * y) ^ ab.2) := by
        rw [pow_succ',mul_pow,mul_pow]; ring

private lemma summable_dy_of_lt {b : ℕ → ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hb : ∀ m n, |b m n| ≤ (2 : ℝ) ^ m * (2 * C) ^ n) {x y : ℝ}
    (hx : 2 * x < 1) (hx0 : 0 ≤ x) (hy : 2 * C * y < 1) (hy0 : 0 ≤ y) :
    Summable (fun ab : ℕ × ℕ => (ab.2 + 1 : ℝ) * |b ab.1 (ab.2 + 1)| * x ^ ab.1 * y ^ ab.2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ab => ?_)
    (((summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * x) hx).mul_of_nonneg
      (summable_succ_mul_pow (by positivity : 0 ≤ 2 * C * y) hy)
      (fun _ => by positivity) (fun _ => by positivity)).mul_left (2 * C))
  calc (ab.2 + 1 : ℝ) * |b ab.1 (ab.2 + 1)| * x ^ ab.1 * y ^ ab.2
      ≤ (ab.2 + 1 : ℝ) * ((2 : ℝ) ^ ab.1 * (2 * C) ^ (ab.2 + 1)) * x ^ ab.1 * y ^ ab.2 := by
        gcongr; exact hb _ _
    _ = (2 * C) * ((2 * x) ^ ab.1 * ((ab.2 + 1 : ℝ) * (2 * C * y) ^ ab.2)) := by
        rw [pow_succ',mul_pow,mul_pow]; ring

private lemma summable_of_shift_x {f : ℕ × ℕ → ℝ} (hz : ∀ n, f (0, n) = 0)
    (hs : Summable (fun ab : ℕ × ℕ => f (ab.1 + 1, ab.2))) :
    Summable f ∧ ∑' ab : ℕ × ℕ, f ab = ∑' ab : ℕ × ℕ, f (ab.1 + 1, ab.2) := by
  have hinj : Function.Injective (fun ab : ℕ × ℕ => (ab.1 + 1, ab.2)) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h; cases h; rfl
  have hsup : ∀ ab, ab ∉ Set.range (fun ab : ℕ × ℕ => (ab.1 + 1, ab.2)) → f ab = 0 := by
    rintro ⟨m,n⟩ hm; cases m with
    | zero => exact hz n
    | succ m => exact absurd ⟨(m,n),rfl⟩ hm
  have hh := (hinj.hasSum_iff hsup).mp hs.hasSum
  exact ⟨hh.summable,hh.tsum_eq⟩

private lemma summable_of_shift_y {f : ℕ × ℕ → ℝ} (hz : ∀ m, f (m, 0) = 0)
    (hs : Summable (fun ab : ℕ × ℕ => f (ab.1, ab.2 + 1))) :
    Summable f ∧ ∑' ab : ℕ × ℕ, f ab = ∑' ab : ℕ × ℕ, f (ab.1, ab.2 + 1) := by
  have hinj : Function.Injective (fun ab : ℕ × ℕ => (ab.1, ab.2 + 1)) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h; cases h; rfl
  have hsup : ∀ ab, ab ∉ Set.range (fun ab : ℕ × ℕ => (ab.1, ab.2 + 1)) → f ab = 0 := by
    rintro ⟨m,n⟩ hm; cases n with
    | zero => exact hz m
    | succ n => exact absurd ⟨(m,n),rfl⟩ hm
  have hh := (hinj.hasSum_iff hsup).mp hs.hasSum
  exact ⟨hh.summable,hh.tsum_eq⟩

/-- Real-analytic first integral of a 1D analytic slope field:
for any `α : Labels → ℝ` analytic at `q₀`, there exists `Φ : Labels → ℝ`
analytic at `q₀` with `∂₀ Φ(q₀) ≠ 0` and `∂₁ Φ + α ∂₀ Φ = 0` near `q₀`. -/
theorem exists_first_integral {α : Labels → ℝ} {q₀ : Labels} (hα : AnalyticAt ℝ α q₀) :
    ∃ Φ : Labels → ℝ, AnalyticAt ℝ Φ q₀ ∧
      fderiv ℝ Φ q₀ e₁ ≠ 0 ∧
      ∀ᶠ q in 𝓝 q₀, fderiv ℝ Φ q e₂ + α q * fderiv ℝ Φ q e₁ = 0 := by
  obtain ⟨M,S,d,hM1,hS_pos,hd_bound,hd_sum⟩ := extract_series hα
  let b := coeff d
  let C : ℝ := max 1 (4 * M)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hb_bound (m n : ℕ) : |b m n| ≤ (2 : ℝ) ^ m * (2 * C) ^ n :=
    coeff_geom_bound (zero_le_one.trans hM1) hd_bound m n
  let Q : FormalMultilinearSeries ℝ Labels ℝ := fun k =>
    ∑ i ∈ range (k + 1), b i (k - i) • monomial k i
  have hQ_norm (k : ℕ) : ‖Q k‖ ≤ (k + 1 : ℝ) * (2 * C) ^ k := by
    calc ‖Q k‖
        ≤ ∑ i ∈ range (k + 1), ‖b i (k - i) • monomial k i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range (k + 1), (2 * C) ^ k := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_smul,Real.norm_eq_abs]
          calc |b i (k - i)| * ‖monomial k i‖
              ≤ ((2 : ℝ) ^ i * (2 * C) ^ (k - i)) * 1 := by
                gcongr; exact hb_bound _ _; exact monomial_norm_le _ _
            _ ≤ (2 * C) ^ i * (2 * C) ^ (k - i) := by rw [mul_one]; gcongr; linarith
            _ = (2 * C) ^ k := by rw [← pow_add,Nat.add_sub_cancel' hik]
      _ = (k + 1 : ℝ) * (2 * C) ^ k := by simp
  let R : ℝ := (4 * C)⁻¹
  have hR_pos : 0 < R := inv_pos.mpr (by positivity)
  have hR_lt_one : R < 1 := by unfold R; rw [inv_lt_one_iff₀]; right; linarith
  have hQ_rad : ENNReal.ofReal R ≤ Q.radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hR_pos.le]
    apply Q.le_radius_of_summable_norm (r := ⟨R,hR_pos.le⟩)
    refine Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg _) _)) (fun k => ?_)
      (summable_succ_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have hmul : (2 * C) ^ k * R ^ k = (1 / 2 : ℝ) ^ k := by
      rw [← mul_pow]; congr 1; unfold R; field_simp; ring
    calc ‖Q k‖ * R ^ k
        ≤ ((k + 1 : ℝ) * (2 * C) ^ k) * R ^ k := by gcongr; exact hQ_norm k
      _ = (k + 1 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [mul_assoc,hmul]
  let u' : Labels → ℝ := Q.sum
  have hps : HasFPowerSeriesOnBall u' Q 0 (ENNReal.ofReal R) := by
    refine ⟨hQ_rad,ENNReal.ofReal_pos.mpr hR_pos,fun {q} hq => ?_⟩
    rw [zero_add]
    exact (Q.summable (lt_of_lt_of_le hq hQ_rad)).hasSum
  have hu'_ana : AnalyticAt ℝ u' 0 :=
    hps.analyticAt_of_mem (by rw [Metric.mem_eball,edist_self]; exact ENNReal.ofReal_pos.mpr hR_pos)
  have hlt_bounds {r₁ : ℝ} (hr₁ : r₁ < R) (hr₁0 : 0 ≤ r₁) : 2 * r₁ < 1 ∧ 2 * C * r₁ < 1 := by
    have hpos : 0 < 4 * C := by positivity
    refine ⟨?_,?_⟩
    · nlinarith [mul_inv_cancel₀ hpos.ne',show r₁ < (4 * C)⁻¹ from hr₁]
    · calc 2 * C * r₁ < 2 * C * (4 * C)⁻¹ := by gcongr
        _ = 1 / 2 := by field_simp; ring
        _ < 1 := by norm_num
  have hsum_b (q : Labels) (hq : ‖q‖ < R) :
      Summable (fun ab : ℕ × ℕ => b ab.1 ab.2 * q 0 ^ ab.1 * q 1 ^ ab.2) := by
    have h0 := hlt_bounds ((norm_le_pi_norm q 0).trans_lt hq) (abs_nonneg _)
    have h1 := hlt_bounds ((norm_le_pi_norm q 1).trans_lt hq) (abs_nonneg _)
    refine Summable.of_norm_bounded (g := fun ab : ℕ × ℕ =>
        (2 * |q 0|) ^ ab.1 * (2 * C * |q 1|) ^ ab.2)
      ((summable_geometric_of_lt_one (by positivity) h0.1).mul_of_nonneg
        (summable_geometric_of_lt_one (by positivity) h1.2)
        (fun _ => by positivity) (fun _ => by positivity)) fun ab => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_pow]
    calc |b ab.1 ab.2| * |q 0| ^ ab.1 * |q 1| ^ ab.2
        ≤ ((2 : ℝ) ^ ab.1 * (2 * C) ^ ab.2) * |q 0| ^ ab.1 * |q 1| ^ ab.2 := by
          gcongr; exact hb_bound _ _
      _ = (2 * |q 0|) ^ ab.1 * (2 * C * |q 1|) ^ ab.2 := by rw [mul_pow,mul_pow]; ring
  have hu'_eq (q : Labels) (hq : ‖q‖ < R) :
      HasSum (fun ab : ℕ × ℕ => b ab.1 ab.2 * q 0 ^ ab.1 * q 1 ^ ab.2) (u' q) := by
    have hsm := hsum_b q hq
    have hgroup : HasSum (fun k : ℕ => Q k (fun _ => q))
        (∑' ab : ℕ × ℕ, b ab.1 ab.2 * q 0 ^ ab.1 * q 1 ^ ab.2) :=
      (hasSum_group_antidiag hsm).congr_fun fun k => by
        have hsum_eval : ∀ (s : Finset ℕ) (g : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin k => Labels) ℝ),
            (∑ i ∈ s, g i) (fun _ => q) = ∑ i ∈ s, g i (fun _ => q) := by
          intro s g; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        change (∑ i ∈ range (k + 1), b i (k - i) • monomial k i) (fun _ => q) =
          ∑ i ∈ range (k + 1), b i (k - i) * q 0 ^ i * q 1 ^ (k - i)
        rw [hsum_eval]
        refine Finset.sum_congr rfl fun i hi => ?_
        change b i (k - i) * monomial k i (fun _ => q) =
          b i (k - i) * q 0 ^ i * q 1 ^ (k - i)
        rw [monomial_apply k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) q, mul_assoc]
    have hmem : q ∈ Metric.eball 0 (ENNReal.ofReal R) := by
      rw [Metric.mem_eball,edist_zero_right,eNorm_eq_nnNorm,← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hq
    have hu := hps.hasSum hmem
    rw [zero_add] at hu
    exact hgroup.unique hu ▸ hsm.hasSum
  have hdx_eq (q : Labels) (hq : ‖q‖ < R) :
      HasSum (fun ab : ℕ × ℕ => (ab.1 + 1 : ℝ) * b (ab.1 + 1) ab.2 * q 0 ^ ab.1 * q 1 ^ ab.2)
        (fderiv ℝ u' q e₁) := by
    let r₁ : ℝ := (‖q‖ + R) / 2
    have hq_r1 : ‖q‖ < r₁ := by unfold r₁; linarith
    have hr1_R : r₁ < R := by unfold r₁; linarith
    have hr1_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg q) hq_r1
    have hb1 := hlt_bounds hr1_R hr1_pos.le
    let ε : ℝ := r₁ - ‖q‖
    have hε : 0 < ε := sub_pos.mpr hq_r1
    let g (ab : ℕ × ℕ) (t : ℝ) : ℝ := b ab.1 ab.2 * (q 0 + t) ^ ab.1 * q 1 ^ ab.2
    let g' (ab : ℕ × ℕ) (t : ℝ) : ℝ :=
      (ab.1 : ℝ) * b ab.1 ab.2 * (q 0 + t) ^ (ab.1 - 1) * q 1 ^ ab.2
    let maj (ab : ℕ × ℕ) : ℝ := (ab.1 : ℝ) * |b ab.1 ab.2| * r₁ ^ (ab.1 - 1) * r₁ ^ ab.2
    have hmaj : Summable maj :=
      (summable_of_shift_x (f := maj) (fun n => by simp [maj])
        ((summable_dx_of_lt hCpos hb_bound hb1.1 hr1_pos.le hb1.2 hr1_pos.le).congr
          fun ab => by simp [maj])).1
    have hgd := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
      (t := Metric.ball (0 : ℝ) ε) (y₀ := (0 : ℝ)) (y := (0 : ℝ)) (u := maj)
      hmaj Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (fun ab t _ => by
        change HasDerivAt (fun s => b ab.1 ab.2 * (q 0 + s) ^ ab.1 * q 1 ^ ab.2)
          ((ab.1 : ℝ) * b ab.1 ab.2 * (q 0 + t) ^ (ab.1 - 1) * q 1 ^ ab.2) t
        cases hm : ab.1 with
        | zero => simp [pow_zero]; exact hasDerivAt_const _ _
        | succ m =>
          refine ((((hasDerivAt_id' t).const_add (q 0)).pow (m + 1)).const_mul
            (b (m + 1) ab.2) |>.mul_const (q 1 ^ ab.2)).congr_deriv ?_
          simp only [Nat.add_sub_cancel]; push_cast; ring)
      (fun ab t ht => by
        have htε : |t| < ε := by simpa [Metric.mem_ball,Real.dist_eq] using ht
        have hq0 : |q 0 + t| ≤ r₁ := by
          calc |q 0 + t| ≤ |q 0| + |t| := abs_add_le _ _
            _ ≤ ‖q‖ + ε := by gcongr; exact norm_le_pi_norm q 0
            _ = r₁ := by unfold ε; ring
        have hq1 : |q 1| ≤ r₁ := (norm_le_pi_norm q 1).trans hq_r1.le
        rw [Real.norm_eq_abs]
        change |(ab.1 : ℝ) * b ab.1 ab.2 * (q 0 + t) ^ (ab.1 - 1) * q 1 ^ ab.2| ≤
          (ab.1 : ℝ) * |b ab.1 ab.2| * r₁ ^ (ab.1 - 1) * r₁ ^ ab.2
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow,abs_pow]
        gcongr)
      (Metric.mem_ball_self hε)
      ((hu'_eq q hq).summable.congr fun ab => by simp [g])
      (Metric.mem_ball_self hε)
    have hcongr : (fun t : ℝ => u' (q + t • e₁)) =ᶠ[𝓝 0] fun t => ∑' ab, g ab t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
      have htε : |t| < ε := by simpa [Metric.mem_ball,Real.dist_eq] using ht
      have hqt : ‖q + t • e₁‖ < R := by
        calc ‖q + t • e₁‖ ≤ ‖q‖ + ‖t • e₁‖ := norm_add_le _ _
          _ = ‖q‖ + |t| := by rw [norm_smul,Real.norm_eq_abs,norm_e1,mul_one]
          _ < ‖q‖ + ε := by gcongr
          _ = r₁ := by unfold ε; ring
          _ < R := hr1_R
      exact ((hu'_eq _ hqt).congr_fun fun ab => by simp [g,e₁]).tsum_eq.symm
    have hsm' : Summable (fun ab : ℕ × ℕ => g' ab 0) :=
      hmaj.of_norm_bounded fun ab => by
        rw [Real.norm_eq_abs]
        change |(ab.1 : ℝ) * b ab.1 ab.2 * (q 0 + 0) ^ (ab.1 - 1) * q 1 ^ ab.2| ≤
          (ab.1 : ℝ) * |b ab.1 ab.2| * r₁ ^ (ab.1 - 1) * r₁ ^ ab.2
        rw [add_zero,abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow,abs_pow]
        have h0 : |q 0| ≤ r₁ := (norm_le_pi_norm q 0).trans hq_r1.le
        have h1 : |q 1| ≤ r₁ := (norm_le_pi_norm q 1).trans hq_r1.le
        gcongr
    have hinj_x : Function.Injective (fun ab : ℕ × ℕ => (ab.1 + 1, ab.2)) := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h; cases h; rfl
    have hsh := summable_of_shift_x (f := fun ab => g' ab 0) (fun n => by simp [g'])
      (hsm'.comp_injective hinj_x)
    have hval : (∑' ab : ℕ × ℕ, g' ab 0) =
        ∑' ab : ℕ × ℕ, (ab.1 + 1 : ℝ) * b (ab.1 + 1) ab.2 * q 0 ^ ab.1 * q 1 ^ ab.2 :=
      hsh.2.trans (tsum_congr fun ab => by simp [g'])
    have hmem : ‖q‖₊ < ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hq
    have hchain : HasDerivAt (fun t : ℝ => u' (q + t • e₁)) (fderiv ℝ u' q e₁) 0 := by
      have hd := (hps.hasFDerivAt (by simpa using hmem)).differentiableAt
      have hl : HasDerivAt (fun t : ℝ => q + t • e₁) e₁ 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e₁).const_add q
      exact (by simpa using hd.hasFDerivAt : HasFDerivAt u' (fderiv ℝ u' q) (q + (0 : ℝ) • e₁)).comp_hasDerivAt 0 hl
    rw [hchain.unique ((hval ▸ hgd).congr_of_eventuallyEq hcongr)]
    exact ((hsm'.comp_injective hinj_x).congr fun ab => by simp [g']).hasSum
  have hdy_eq (q : Labels) (hq : ‖q‖ < R) :
      HasSum (fun ab : ℕ × ℕ => (ab.2 + 1 : ℝ) * b ab.1 (ab.2 + 1) * q 0 ^ ab.1 * q 1 ^ ab.2)
        (fderiv ℝ u' q e₂) := by
    let r₁ : ℝ := (‖q‖ + R) / 2
    have hq_r1 : ‖q‖ < r₁ := by unfold r₁; linarith
    have hr1_R : r₁ < R := by unfold r₁; linarith
    have hr1_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg q) hq_r1
    have hb1 := hlt_bounds hr1_R hr1_pos.le
    let ε : ℝ := r₁ - ‖q‖
    have hε : 0 < ε := sub_pos.mpr hq_r1
    let g (ab : ℕ × ℕ) (t : ℝ) : ℝ := b ab.1 ab.2 * q 0 ^ ab.1 * (q 1 + t) ^ ab.2
    let g' (ab : ℕ × ℕ) (t : ℝ) : ℝ :=
      (ab.2 : ℝ) * b ab.1 ab.2 * q 0 ^ ab.1 * (q 1 + t) ^ (ab.2 - 1)
    let maj (ab : ℕ × ℕ) : ℝ := (ab.2 : ℝ) * |b ab.1 ab.2| * r₁ ^ ab.1 * r₁ ^ (ab.2 - 1)
    have hmaj : Summable maj :=
      (summable_of_shift_y (f := maj) (fun m => by simp [maj])
        ((summable_dy_of_lt hCpos hb_bound hb1.1 hr1_pos.le hb1.2 hr1_pos.le).congr
          fun ab => by simp [maj])).1
    have hgd := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
      (t := Metric.ball (0 : ℝ) ε) (y₀ := (0 : ℝ)) (y := (0 : ℝ)) (u := maj)
      hmaj Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (fun ab t _ => by
        change HasDerivAt (fun s => b ab.1 ab.2 * q 0 ^ ab.1 * (q 1 + s) ^ ab.2)
          ((ab.2 : ℝ) * b ab.1 ab.2 * q 0 ^ ab.1 * (q 1 + t) ^ (ab.2 - 1)) t
        cases hn : ab.2 with
        | zero => simp [pow_zero]; exact hasDerivAt_const _ _
        | succ n =>
          refine ((((hasDerivAt_id' t).const_add (q 1)).pow (n + 1)).const_mul
            (b ab.1 (n + 1) * q 0 ^ ab.1)).congr_deriv ?_
          simp only [Nat.add_sub_cancel]; push_cast; ring)
      (fun ab t ht => by
        have htε : |t| < ε := by simpa [Metric.mem_ball,Real.dist_eq] using ht
        have hq1 : |q 1 + t| ≤ r₁ := by
          calc |q 1 + t| ≤ |q 1| + |t| := abs_add_le _ _
            _ ≤ ‖q‖ + ε := by gcongr; exact norm_le_pi_norm q 1
            _ = r₁ := by unfold ε; ring
        have hq0 : |q 0| ≤ r₁ := (norm_le_pi_norm q 0).trans hq_r1.le
        rw [Real.norm_eq_abs]
        change |(ab.2 : ℝ) * b ab.1 ab.2 * q 0 ^ ab.1 * (q 1 + t) ^ (ab.2 - 1)| ≤
          (ab.2 : ℝ) * |b ab.1 ab.2| * r₁ ^ ab.1 * r₁ ^ (ab.2 - 1)
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow,abs_pow]
        gcongr)
      (Metric.mem_ball_self hε)
      ((hu'_eq q hq).summable.congr fun ab => by simp [g])
      (Metric.mem_ball_self hε)
    have hcongr : (fun t : ℝ => u' (q + t • e₂)) =ᶠ[𝓝 0] fun t => ∑' ab, g ab t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
      have htε : |t| < ε := by simpa [Metric.mem_ball,Real.dist_eq] using ht
      have hqt : ‖q + t • e₂‖ < R := by
        calc ‖q + t • e₂‖ ≤ ‖q‖ + ‖t • e₂‖ := norm_add_le _ _
          _ = ‖q‖ + |t| := by rw [norm_smul,Real.norm_eq_abs,norm_e2,mul_one]
          _ < ‖q‖ + ε := by gcongr
          _ = r₁ := by unfold ε; ring
          _ < R := hr1_R
      exact ((hu'_eq _ hqt).congr_fun fun ab => by simp [g,e₂]).tsum_eq.symm
    have hsm' : Summable (fun ab : ℕ × ℕ => g' ab 0) :=
      hmaj.of_norm_bounded fun ab => by
        rw [Real.norm_eq_abs]
        change |(ab.2 : ℝ) * b ab.1 ab.2 * q 0 ^ ab.1 * (q 1 + 0) ^ (ab.2 - 1)| ≤
          (ab.2 : ℝ) * |b ab.1 ab.2| * r₁ ^ ab.1 * r₁ ^ (ab.2 - 1)
        rw [add_zero,abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow,abs_pow]
        have h0 : |q 0| ≤ r₁ := (norm_le_pi_norm q 0).trans hq_r1.le
        have h1 : |q 1| ≤ r₁ := (norm_le_pi_norm q 1).trans hq_r1.le
        gcongr
    have hinj_y : Function.Injective (fun ab : ℕ × ℕ => (ab.1, ab.2 + 1)) := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h; cases h; rfl
    have hsh := summable_of_shift_y (f := fun ab => g' ab 0) (fun m => by simp [g'])
      (hsm'.comp_injective hinj_y)
    have hval : (∑' ab : ℕ × ℕ, g' ab 0) =
        ∑' ab : ℕ × ℕ, (ab.2 + 1 : ℝ) * b ab.1 (ab.2 + 1) * q 0 ^ ab.1 * q 1 ^ ab.2 :=
      hsh.2.trans (tsum_congr fun ab => by simp [g'])
    have hmem : ‖q‖₊ < ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hq
    have hchain : HasDerivAt (fun t : ℝ => u' (q + t • e₂)) (fderiv ℝ u' q e₂) 0 := by
      have hd := (hps.hasFDerivAt (by simpa using hmem)).differentiableAt
      have hl : HasDerivAt (fun t : ℝ => q + t • e₂) e₂ 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e₂).const_add q
      exact (by simpa using hd.hasFDerivAt : HasFDerivAt u' (fderiv ℝ u' q) (q + (0 : ℝ) • e₂)).comp_hasDerivAt 0 hl
    rw [hchain.unique ((hval ▸ hgd).congr_of_eventuallyEq hcongr)]
    exact ((hsm'.comp_injective hinj_y).congr fun ab => by simp [g']).hasSum
  have hpde (q : Labels) (hq : ‖q‖ < R) :
      fderiv ℝ u' q e₂ + α (q₀ + S⁻¹ • q) * fderiv ℝ u' q e₁ = 0 := by
    have hq1 : ‖q‖ < 1 := lt_trans hq hR_lt_one
    have hA := hd_sum q hq1
    have hX := hdx_eq q hq
    have hY := hdy_eq q hq
    have hA_abs : Summable (fun ab : ℕ × ℕ => |d ab.1 ab.2 * q 0 ^ ab.1 * q 1 ^ ab.2|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ab => ?_)
        (((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_of_nonneg
          (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
          (fun _ => by positivity) (fun _ => by positivity)).mul_left M)
      rw [abs_mul,abs_mul,abs_pow,abs_pow]
      have h0 : |q 0| ≤ 1 := (norm_le_pi_norm q 0).trans hq1.le
      have h1 : |q 1| ≤ 1 := (norm_le_pi_norm q 1).trans hq1.le
      calc |d ab.1 ab.2| * |q 0| ^ ab.1 * |q 1| ^ ab.2
          ≤ (M * (1 / 2 : ℝ) ^ ab.1 * (1 / 2 : ℝ) ^ ab.2) * 1 * 1 := by
            gcongr; exact hd_bound _ _; exact pow_le_one₀ (abs_nonneg _) h0
            exact pow_le_one₀ (abs_nonneg _) h1
        _ = M * ((1 / 2 : ℝ) ^ ab.1 * (1 / 2 : ℝ) ^ ab.2) := by ring
    have hb0 := hlt_bounds ((norm_le_pi_norm q 0).trans_lt hq) (abs_nonneg _)
    have hb1 := hlt_bounds ((norm_le_pi_norm q 1).trans_lt hq) (abs_nonneg _)
    have hX_abs : Summable (fun ab : ℕ × ℕ =>
        |(ab.1 + 1 : ℝ) * b (ab.1 + 1) ab.2 * q 0 ^ ab.1 * q 1 ^ ab.2|) :=
      (summable_dx_of_lt hCpos hb_bound hb0.1 (abs_nonneg _) hb1.2 (abs_nonneg _)).congr fun ab => by
        rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by positivity : (0 : ℝ) < ab.1 + 1),abs_pow,abs_pow,
          Real.norm_eq_abs,Real.norm_eq_abs]
    have hprod_sum : Summable (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
        (d z.1.1 z.1.2 * q 0 ^ z.1.1 * q 1 ^ z.1.2) *
          ((z.2.1 + 1 : ℝ) * b (z.2.1 + 1) z.2.2 * q 0 ^ z.2.1 * q 1 ^ z.2.2)) :=
      (hA_abs.mul_of_nonneg hX_abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).of_norm_bounded
        fun z => by rw [Real.norm_eq_abs,abs_mul]
    have hmul := hA.mul hX hprod_sum
    have hregroup : HasSum (fun mn : ℕ × ℕ =>
        (∑ i ∈ range (mn.1 + 1), ∑ j ∈ range (mn.2 + 1),
          d i j * (mn.1 - i + 1 : ℝ) * b (mn.1 - i + 1) (mn.2 - j)) *
          q 0 ^ mn.1 * q 1 ^ mn.2)
        (α (q₀ + S⁻¹ • q) * fderiv ℝ u' q e₁) := by
      have h0 := hasSum_group_pair hprod_sum
      rw [hmul.tsum_eq] at h0
      exact h0.congr_fun fun ⟨m,n⟩ => by
        dsimp only
        rw [Finset.sum_mul,Finset.sum_mul]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.cast_sub him,
            show q 0 ^ m = q 0 ^ i * q 0 ^ (m - i) by rw [← pow_add,Nat.add_sub_cancel' him],
            show q 1 ^ n = q 1 ^ j * q 1 ^ (n - j) by rw [← pow_add,Nat.add_sub_cancel' hjn]]
        ring
    have hzero : (fun mn : ℕ × ℕ =>
        ((mn.2 + 1 : ℝ) * b mn.1 (mn.2 + 1) +
          ∑ i ∈ range (mn.1 + 1), ∑ j ∈ range (mn.2 + 1),
            d i j * (mn.1 - i + 1 : ℝ) * b (mn.1 - i + 1) (mn.2 - j)) *
          q 0 ^ mn.1 * q 1 ^ mn.2) = fun _ => 0 := by
      funext ⟨m,n⟩
      have hb_rec : b m (n + 1) = -((n + 1 : ℝ)⁻¹) *
          ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
            d i j * (m - i + 1 : ℝ) * b (m - i + 1) (n - j) := by
        dsimp only [b]; rw [coeff]
      rw [hb_rec]
      have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have hcoeff_sum' : HasSum (fun mn : ℕ × ℕ =>
        ((mn.2 + 1 : ℝ) * b mn.1 (mn.2 + 1) +
          ∑ i ∈ range (mn.1 + 1), ∑ j ∈ range (mn.2 + 1),
            d i j * (mn.1 - i + 1 : ℝ) * b (mn.1 - i + 1) (mn.2 - j)) *
          q 0 ^ mn.1 * q 1 ^ mn.2)
        (fderiv ℝ u' q e₂ + α (q₀ + S⁻¹ • q) * fderiv ℝ u' q e₁) :=
      (hY.add hregroup).congr_fun fun ⟨m,n⟩ => by dsimp only; ring
    rw [hzero] at hcoeff_sum'
    exact hcoeff_sum'.unique hasSum_zero
  let Φ : Labels → ℝ := fun q => u' (S • (q - q₀))
  let hL : Labels →L[ℝ] Labels := S • ContinuousLinearMap.id ℝ Labels
  have hΦ_ana : AnalyticAt ℝ Φ q₀ := by
    have ht : AnalyticAt ℝ (fun q : Labels => S • (q - q₀)) q₀ :=
      (show ContDiffAt ℝ ω (fun q : Labels => S • (q - q₀)) q₀ by fun_prop).analyticAt
    exact AnalyticAt.comp (g := u') (f := fun q : Labels => S • (q - q₀))
      (by simpa only [sub_self, smul_zero] using hu'_ana) ht
  have hfderiv_Φ (q : Labels) (hq : ‖S • (q - q₀)‖ < R) (v : Labels) :
      fderiv ℝ Φ q v = S * fderiv ℝ u' (S • (q - q₀)) v := by
    have hmem : (‖S • (q - q₀)‖₊ : ENNReal) < ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hq
    have hd_u : HasFDerivAt u' (fderiv ℝ u' (S • (q - q₀))) (S • (q - q₀)) := by
      have h := hps.hasFDerivAt hmem
      rw [zero_add] at h
      exact h.differentiableAt.hasFDerivAt
    have hd_a : HasFDerivAt (fun x : Labels => S • (x - q₀)) hL q :=
      ((hasFDerivAt_id q).sub_const q₀).const_smul S
    change fderiv ℝ (u' ∘ fun x => S • (x - q₀)) q v = _
    rw [(hd_u.comp q hd_a).fderiv]
    simp [hL]
  refine ⟨Φ,hΦ_ana,?_,?_⟩
  · rw [hfderiv_Φ q₀ (by simp [hR_pos])]
    simp only [sub_self,smul_zero]
    have h1 := hdx_eq 0 (by simp [hR_pos])
    have hz : (fun ab : ℕ × ℕ => (ab.1 + 1 : ℝ) * b (ab.1 + 1) ab.2 * (0 : Labels) 0 ^ ab.1 * (0 : Labels) 1 ^ ab.2) =
        fun ab => if ab = (0,0) then 1 else 0 := by
      funext ⟨m,n⟩
      cases m with
      | zero =>
        cases n with
        | zero => simp [b,coeff]
        | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
      | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
    rw [hz] at h1
    have hval : fderiv ℝ u' 0 e₁ = 1 := ((hasSum_ite_eq (0,0) (1 : ℝ)).unique h1).symm
    rw [hval,mul_one]
    exact hS_pos.ne'
  · have hcont : ContinuousAt (fun q : Labels => S • (q - q₀)) q₀ :=
      hL.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    have hev : ∀ᶠ q in 𝓝 q₀, S • (q - q₀) ∈ Metric.ball (0 : Labels) R :=
      hcont.eventually (by
        dsimp only; rw [sub_self, smul_zero]; exact Metric.ball_mem_nhds (0 : Labels) hR_pos)
    filter_upwards [hev] with q hq
    have hqn : ‖S • (q - q₀)‖ < R := by simpa [Metric.mem_ball,dist_zero_right] using hq
    rw [hfderiv_Φ q hqn e₂,hfderiv_Φ q hqn e₁]
    have hp := hpde (S • (q - q₀)) hqn
    rw [show q₀ + S⁻¹ • (S • (q - q₀)) = q by
      rw [smul_smul,inv_mul_cancel₀ hS_pos.ne',one_smul,add_sub_cancel]] at hp
    linear_combination S * hp

end FirstIntegral
end Heat.Flows
