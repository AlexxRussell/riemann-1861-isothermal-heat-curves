module

public import Heat.Global.RayReachComplex
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-! Global holomorphic extension on `Ω_ℂ = ⋃_{X ∈ B_R(0)} B^ℂ_{D(X)/32}(X)`
(`prop:reach(1)`), overlap uniqueness via the 1D slice identity principle,
holomorphicity of `w ↦ u_ℂ(ξ + d(θ) g(w) θ, t)` on the entire unit disk `𝔻`,
exact convergent Taylor series along every ray `[0, d(θ))`, and Cauchy
radius-`≥ 1` coefficient bounds (`prop:reach(2)` necessity). -/

noncomputable section
namespace Heat.Global.RayReach
open Real Filter Set MeasureTheory Heat.Flows Heat.Flows.RayReach Heat.Flows.Thermal
open scoped Topology

/-- The global complex domain `⋃_{X ∈ B_R(0)} B^ℂ_{D(X)/32}(X)`. -/
def domainC (R : ℝ) : Set (Fin 3 → ℂ) :=
  ⋃ X ∈ openBallR R, cBall X ((R - euclNorm X) / 32)

lemma isOpen_domainC (R : ℝ) : IsOpen (domainC R) :=
  isOpen_biUnion fun X _ => isOpen_cBall X ((R - euclNorm X) / 32)

lemma toC_mem_domainC {R : ℝ} {x : Point} (hx : x ∈ openBallR R) : toC x ∈ domainC R := by
  refine mem_biUnion hx ?_
  change cDistSq (toC x) x < ((R - euclNorm x) / 32) ^ 2
  have h0 : cDistSq (toC x) x = 0 := by simp [cDistSq, toC]
  rw [h0]
  have hD : 0 < R - euclNorm x := sub_pos.mpr hx
  positivity

/-- 1D complex-slice identity principle: a holomorphic function on a convex
open set `Ω ⊆ ℂ³` that vanishes on a real neighborhood of `rePt z ∈ Ω` vanishes
at `z`. Uses only 1-variable `AnalyticAt.frequently_zero_iff_eventually_zero`
and `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`. -/
theorem eq_zero_of_real_nhds_zero {Ω : Set (Fin 3 → ℂ)} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {f : (Fin 3 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {z : Fin 3 → ℂ} (hre : toC (rePt z) ∈ Ω) (hz : z ∈ Ω)
    (hvan : ∀ᶠ x in 𝓝 (rePt z), f (toC x) = 0) :
    f z = 0 := by
  let line : ℂ → (Fin 3 → ℂ) := fun ζ => toC (rePt z) + ζ • (z - toC (rePt z))
  let S : Set ℂ := line ⁻¹' Ω
  have hline_cont : Continuous line := by
    change Continuous fun ζ : ℂ => toC (rePt z) + ζ • (z - toC (rePt z))
    fun_prop
  have hS_open : IsOpen S := hopen.preimage hline_cont
  have hS_conv : Convex ℝ S := by
    intro a ha b hb u v hu hv huv
    change line (u • a + v • b) ∈ Ω
    have haff : line (u • a + v • b) = u • line a + v • line b := by
      funext i
      simp only [line, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul]
      have h1 : (u : ℂ) + (v : ℂ) = 1 := by exact_mod_cast huv
      linear_combination -(toC (rePt z) i) * h1
    rw [haff]
    exact hconv ha hb hu hv huv
  have h0S : (0 : ℂ) ∈ S := by change line 0 ∈ Ω; simpa [line] using hre
  have h1S : (1 : ℂ) ∈ S := by change line 1 ∈ Ω; simpa [line] using hz
  let g : ℂ → ℂ := f ∘ line
  have hline_diff : Differentiable ℂ line := by
    intro ζ
    have hc (i : Fin 3) : DifferentiableAt ℂ (fun w : ℂ => line w i) ζ := by
      change DifferentiableAt ℂ (fun w : ℂ => (rePt z i : ℂ) + w * (z i - (rePt z i : ℂ))) ζ
      exact (differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))
    exact differentiableAt_pi.mpr hc
  have hg_diff : DifferentiableOn ℂ g S :=
    hf.comp hline_diff.differentiableOn (fun _ hζ => hζ)
  have hg_ana : AnalyticOnNhd ℂ g S := hg_diff.analyticOnNhd hS_open
  -- Along the imaginary axis `ζ = I * s` (`s ∈ ℝ`), `line (I * s)` is purely real!
  have hreal_axis (s : ℝ) : line (Complex.I * (s : ℂ)) = toC (rePt z - s • imPt z) := by
    funext i
    simp only [line, toC, rePt, imPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    apply Complex.ext
    · simp; ring
    · simp
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, g (Complex.I * (s : ℂ)) = 0 := by
    have hcont_s : Continuous (fun s : ℝ => rePt z - s • imPt z) := by fun_prop
    have ht : Tendsto (fun s : ℝ => rePt z - s • imPt z) (𝓝 0) (𝓝 (rePt z)) := by
      simpa using hcont_s.tendsto 0
    filter_upwards [ht.eventually hvan] with s hs
    change f (line (Complex.I * (s : ℂ))) = 0
    rw [hreal_axis s]
    exact hs
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), g ζ = 0 := by
    have ht_inv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_seq : Tendsto (fun n : ℕ => Complex.I * ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (Complex.continuous_ofReal.tendsto 0).comp ht_inv
        simpa using this.const_mul Complex.I
      · exact Eventually.of_forall fun n => by
          apply mul_ne_zero Complex.I_ne_zero
          exact_mod_cast (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))
    exact (Filter.frequently_map.mpr ((ht_inv.eventually hsmall).frequently)).filter_mono ht_seq
  have hev : g =ᶠ[𝓝 (0 : ℂ)] 0 :=
    (hg_ana 0 h0S).frequently_zero_iff_eventually_zero.mp hfreq
  have heq := hg_ana.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
    hS_conv.isPreconnected h0S hev h1S
  simpa [g, line] using heq

/-- Two holomorphic functions on `cBall X₁ ρ₁` and `cBall X₂ ρ₂` that agree
with the same real function on `openBallR R` agree identically on the overlap. -/
lemma local_ext_unique {R : ℝ} {X₁ X₂ : Point} {ρ₁ ρ₂ : ℝ}
    {f₁ f₂ : (Fin 3 → ℂ) → ℂ} {u₀ : Scalar}
    (hf₁ : DifferentiableOn ℂ f₁ (cBall X₁ ρ₁))
    (hf₂ : DifferentiableOn ℂ f₂ (cBall X₂ ρ₂))
    (hr₁ : ∀ x ∈ openBallR R, toC x ∈ cBall X₁ ρ₁ → f₁ (toC x) = (u₀ x : ℂ))
    (hr₂ : ∀ x ∈ openBallR R, toC x ∈ cBall X₂ ρ₂ → f₂ (toC x) = (u₀ x : ℂ))
    {z : Fin 3 → ℂ} (hz₁ : z ∈ cBall X₁ ρ₁) (hz₂ : z ∈ cBall X₂ ρ₂)
    (hreB : rePt z ∈ openBallR R) :
    f₁ z = f₂ z := by
  let Ω := cBall X₁ ρ₁ ∩ cBall X₂ ρ₂
  have hopen : IsOpen Ω := (isOpen_cBall X₁ ρ₁).inter (isOpen_cBall X₂ ρ₂)
  have hconv : Convex ℝ Ω := (cBall_convex X₁ ρ₁).inter (cBall_convex X₂ ρ₂)
  have hre : toC (rePt z) ∈ Ω := ⟨cBall_sub_re_mem hz₁, cBall_sub_re_mem hz₂⟩
  have hdiff : DifferentiableOn ℂ (fun w => f₁ w - f₂ w) Ω :=
    (hf₁.mono inter_subset_left).sub (hf₂.mono inter_subset_right)
  have hcont_toC : Continuous toC := by
    unfold toC
    exact continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hvan : ∀ᶠ x in 𝓝 (rePt z), (f₁ (toC x) - f₂ (toC x)) = 0 := by
    have h1 : ∀ᶠ x in 𝓝 (rePt z), x ∈ openBallR R := (isOpen_openBallR R).mem_nhds hreB
    have h2 : ∀ᶠ x in 𝓝 (rePt z), toC x ∈ Ω := hcont_toC.continuousAt.eventually (hopen.mem_nhds hre)
    filter_upwards [h1, h2] with x hxB hxΩ
    rw [hr₁ x hxB hxΩ.1, hr₂ x hxB hxΩ.2, sub_self]
  have hz0 := eq_zero_of_real_nhds_zero hopen hconv hdiff hre ⟨hz₁, hz₂⟩ hvan
  exact sub_eq_zero.mp hz0

private lemma cBall_re_in_openBallR {R : ℝ} {X : Point} (hX : X ∈ openBallR R)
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
    rw [← sq_le_sq₀ (euclNorm_nonneg _) (add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _)),
      add_sq, euclNorm_sq, euclNorm_sq, euclNorm_sq]
    have hcs : X ⬝ᵥ (rePt z - X) ≤ euclNorm X * euclNorm (rePt z - X) := by
      have hsq : (X ⬝ᵥ (rePt z - X)) ^ 2 ≤ normSq X * normSq (rePt z - X) := by
        simp only [normSq, dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (X 0 * (rePt z - X) 1 - X 1 * (rePt z - X) 0),
          sq_nonneg (X 0 * (rePt z - X) 2 - X 2 * (rePt z - X) 0),
          sq_nonneg (X 1 * (rePt z - X) 2 - X 2 * (rePt z - X) 1)]
      have hm : (X ⬝ᵥ (rePt z - X)) ^ 2 ≤ (euclNorm X * euclNorm (rePt z - X)) ^ 2 := by
        rw [mul_pow, euclNorm_sq, euclNorm_sq]; exact hsq
      exact le_of_abs_le ((sq_le_sq.mp hm).trans_eq
        (abs_of_nonneg (mul_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _))))
    have heq : normSq (rePt z) = normSq X + 2 * (X ⬝ᵥ (rePt z - X)) + normSq (rePt z - X) := by
      simp only [normSq, dotProduct, Pi.sub_apply, Fin.sum_univ_three]; ring
    linarith
  linarith

/-- Global holomorphic spatial extension (`prop:reach(1)`): every classical heat
solution `u ∈ C^{2,1}(B_R(0) × I)` admits a unique holomorphic extension `uC` on
`domainC R = ⋃_{X ∈ B_R(0)} B^ℂ_{D(X)/32}(X)` agreeing with `u t` on `B_R(0)`. -/
theorem global_holomorphic_extension {R : ℝ} {I : Set ℝ} {u : ℝ → Scalar}
    (h : ClassicalOn (openBallR R) I u) (hi : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    ∃ uC : (Fin 3 → ℂ) → ℂ,
      DifferentiableOn ℂ uC (domainC R) ∧
      (∀ x ∈ openBallR R, uC (toC x) = (u t x : ℂ)) := by
  classical
  have hloc (X : openBallR R) := local_holomorphic_extension h hi X.2 ht
  choose f hf_diff hf_real using hloc
  let uC : (Fin 3 → ℂ) → ℂ := fun z =>
    if hz : ∃ X : openBallR R, z ∈ cBall X.1 ((R - euclNorm X.1) / 32) then
      f hz.choose z
    else 0
  have huC_eq (X : openBallR R) {z : Fin 3 → ℂ} (hz : z ∈ cBall X.1 ((R - euclNorm X.1) / 32)) :
      uC z = f X z := by
    have hex : ∃ Y : openBallR R, z ∈ cBall Y.1 ((R - euclNorm Y.1) / 32) := ⟨X, hz⟩
    rw [show uC z = f hex.choose z from dite_eq_left hex]
    exact local_ext_unique (hf_diff hex.choose) (hf_diff X) (hf_real hex.choose) (hf_real X)
      hex.choose_spec hz (cBall_re_in_openBallR X.2 hz)
  refine ⟨uC, ?_, ?_⟩
  · intro z hz
    obtain ⟨X, hX, hzX⟩ := mem_iUnion₂.mp hz
    have hmem : cBall X ((R - euclNorm X) / 32) ∈ 𝓝 z :=
      (isOpen_cBall X ((R - euclNorm X) / 32)).mem_nhds hzX
    have hev : uC =ᶠ[𝓝 z] f ⟨X, hX⟩ := by
      filter_upwards [hmem] with w hw
      exact huC_eq ⟨X, hX⟩ hw
    exact (((hf_diff ⟨X, hX⟩).differentiableAt hmem).congr_of_eventuallyEq hev).differentiableWithinAt
  · intro x hx
    have hmem : toC x ∈ cBall x ((R - euclNorm x) / 32) := by
      change cDistSq (toC x) x < ((R - euclNorm x) / 32) ^ 2
      have h0 : cDistSq (toC x) x = 0 := by simp [cDistSq, toC]
      rw [h0]; have : 0 < R - euclNorm x := sub_pos.mpr hx; positivity
    rw [huC_eq ⟨x, hx⟩ hmem]
    exact hf_real ⟨x, hx⟩ x hx hmem

private lemma disk_cauchy_eq {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ {w : ℂ | ‖w‖ < 1})
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    cauchyPowerSeries φ 0 r₁ = cauchyPowerSeries φ 0 r₂ := by
  let R₁ : NNReal := ⟨r₁, hr₁0.le⟩
  let R₂ : NNReal := ⟨r₂, hr₂0.le⟩
  have hcl₁ : Metric.closedBall (0 : ℂ) (R₁ : ℝ) ⊆ {z : ℂ | ‖z‖ < 1} := fun z hz => by
    have : ‖z‖ ≤ (R₁ : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    change ‖z‖ < 1; exact lt_of_le_of_lt this (by exact hr₁1)
  have hcl₂ : Metric.closedBall (0 : ℂ) (R₂ : ℝ) ⊆ {z : ℂ | ‖z‖ < 1} := fun z hz => by
    have : ‖z‖ ≤ (R₂ : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    change ‖z‖ < 1; exact lt_of_le_of_lt this (by exact hr₂1)
  have h1 := ((hφ.mono hcl₁).diffContOnCl_ball Subset.rfl).hasFPowerSeriesOnBall
    (show (0 : NNReal) < R₁ from hr₁0)
  have h2 := ((hφ.mono hcl₂).diffContOnCl_ball Subset.rfl).hasFPowerSeriesOnBall
    (show (0 : NNReal) < R₂ from hr₂0)
  exact h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPowerSeriesAt

private lemma disk_hasSum {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ {w : ℂ | ‖w‖ < 1})
    {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n => ((cauchyPowerSeries φ 0 (1 / 2 : ℝ) n) (fun _ => 1)) * w ^ n) (φ w) := by
  let r : ℝ := (1 + ‖w‖) / 2
  have hr_gt : ‖w‖ < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith [norm_nonneg w]
  let R : NNReal := ⟨r, hr_pos.le⟩
  have hcl : Metric.closedBall (0 : ℂ) (R : ℝ) ⊆ {z : ℂ | ‖z‖ < 1} := fun z hz => by
    have hz' : ‖z‖ ≤ (R : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    change ‖z‖ < 1; exact lt_of_le_of_lt hz' hr_lt
  have hdc : DiffContOnCl ℂ φ (Metric.ball 0 (R : ℝ)) :=
    (hφ.mono hcl).diffContOnCl_ball Subset.rfl
  have hfps := hdc.hasFPowerSeriesOnBall (show (0 : NNReal) < R from hr_pos)
  have hwb : w ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast (show ‖w‖ < r from hr_gt)
  have hs := hfps.hasSum hwb
  have hce := disk_cauchy_eq hφ hr_pos hr_lt (r₂ := 1 / 2) (by norm_num) (by norm_num)
  have heq_t (n : ℕ) : (cauchyPowerSeries φ 0 (R : ℝ) n) (fun _ => w) =
      ((cauchyPowerSeries φ 0 (1 / 2 : ℝ) n) (fun _ => 1)) * w ^ n := by
    rw [show (R : ℝ) = r from rfl, hce]
    have hsmul := (cauchyPowerSeries φ 0 (1 / 2 : ℝ) n).map_smul_univ
      (fun _ : Fin n => w) (fun _ => (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at hsmul
    rw [hsmul, mul_comm]
  simpa [heq_t] using hs

private lemma disk_cauchy_bound {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ {w : ℂ | ‖w‖ < 1})
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖(cauchyPowerSeries φ 0 (1 / 2 : ℝ) n) (fun _ => 1)‖ ≤ M / s ^ n := by
  have hcl : IsCompact (Metric.sphere (0 : ℂ) s) := isCompact_sphere 0 s
  have hsub : Metric.sphere (0 : ℂ) s ⊆ {w : ℂ | ‖w‖ < 1} := fun z hz => by
    change ‖z‖ < 1
    have : ‖z‖ = s := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    linarith
  obtain ⟨M, hM⟩ := hcl.exists_bound_of_continuousOn (hφ.continuousOn.mono hsub)
  have hce := disk_cauchy_eq hφ (r₁ := 1 / 2) (by norm_num) (by norm_num) hs0 hs1
  refine ⟨max M 0, le_max_right _ _, fun n => ?_⟩
  rw [hce, cauchyPowerSeries_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm_inv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [norm_inv, abs_of_pos hpi]
  rw [smul_eq_mul, norm_mul, hnorm_inv]
  have hint := circleIntegral.norm_integral_le_of_norm_le_const
    (f := fun z : ℂ => (1 / (z - 0)) ^ n • (z - 0)⁻¹ • φ z) (c := (0 : ℂ)) (R := s)
    (C := max M 0 / s ^ (n + 1)) hs0.le fun z hz => by
      have hz' : ‖z‖ = s := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      simp only [sub_zero, smul_eq_mul, norm_mul, norm_pow, norm_div, norm_one, norm_inv, hz']
      calc (1 / s) ^ n * (s⁻¹ * ‖φ z‖)
          ≤ (1 / s) ^ n * (s⁻¹ * max M 0) := by gcongr; exact (hM z hz).trans (le_max_left _ _)
        _ = max M 0 / s ^ (n + 1) := by
          rw [one_div, inv_pow, ← mul_assoc, mul_comm (s ^ n)⁻¹ s⁻¹, ← mul_inv, ← pow_succ',
            div_eq_mul_inv, mul_comm]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, s), (1 / (z - 0)) ^ n • (z - 0)⁻¹ • φ z‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * s * (max M 0 / s ^ (n + 1))) := by gcongr
    _ = max M 0 / s ^ n := by field_simp [hpi.ne', hs0.ne']; ring

/-- For every `ξ ∈ B_R(0)`, `θ ∈ S²`, and `t ∈ I`, the pullback
`w ↦ uC (ξ + d(θ) g(w) θ)` is complex-analytic on the ENTIRE open unit disk `𝔻`,
hence equals its convergent Taylor series `∑ P_n w^n` on all of `𝔻`, and
recovers `u t (ξ + r • θ)` along the entire real ray `r ∈ [0, d(θ))` (`prop:reach(2)` necessity). -/
theorem ray_lens_analytic_and_series {R : ℝ} {I : Set ℝ} {u : ℝ → Scalar}
    (h : ClassicalOn (openBallR R) I u) (hi : IsOpen I)
    {t : ℝ} (ht : t ∈ I) {ξ θ : Point} (hR : 0 < R) (hξ : euclNorm ξ < R) (hθ : normSq θ = 1) :
    ∃ (uC : (Fin 3 → ℂ) → ℂ) (P : ℕ → ℂ),
      DifferentiableOn ℂ uC (domainC R) ∧
      (∀ x ∈ openBallR R, uC (toC x) = (u t x : ℂ)) ∧
      AnalyticOnNhd ℂ (fun w => uC (lensPoint R ξ θ w)) {w : ℂ | ‖w‖ < 1} ∧
      (∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n => P n * w ^ n) (uC (lensPoint R ξ θ w))) ∧
      (∀ r : ℝ, 0 ≤ r → r < rayDist R ξ θ →
        HasSum (fun n => P n * (lensInv (lensEps R ξ) r (rayDist R ξ θ) : ℂ) ^ n)
          (u t (ξ + r • θ) : ℂ)) ∧
      (∀ s : ℝ, 0 < s → s < 1 →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖P n‖ ≤ M / s ^ n) := by
  obtain ⟨uC, huC_diff, huC_real⟩ := global_holomorphic_extension h hi ht
  have hmemD (w : ℂ) (hw : ‖w‖ < 1) : lensPoint R ξ θ w ∈ domainC R := by
    obtain ⟨hX, hc⟩ := lens_complex_ball hR hξ hθ hw
    refine mem_biUnion hX ?_
    change cDistSq (lensPoint R ξ θ w) _ < ((R - euclNorm _) / 32) ^ 2
    have hD : 0 < R - euclNorm (ξ + ((lensMap (lensEps R ξ) w).re * rayDist R ξ θ) • θ) :=
      sub_pos.mpr hX
    calc cDistSq (lensPoint R ξ θ w) _
        < ((R - euclNorm _) / 64) ^ 2 := hc
      _ < ((R - euclNorm _) / 32) ^ 2 := by nlinarith
  have hφ_diff : DifferentiableOn ℂ (fun w => uC (lensPoint R ξ θ w)) {w : ℂ | ‖w‖ < 1} := by
    intro w hw
    have hlens : DifferentiableAt ℂ (lensPoint R ξ θ) w := by
      refine differentiableAt_pi.mpr fun i => ?_
      change DifferentiableAt ℂ
        (fun z : ℂ => (ξ i : ℂ) + (rayDist R ξ θ : ℂ) * lensMap (lensEps R ξ) z * (θ i : ℂ)) w
      exact (differentiableAt_const _).add
        (((differentiableAt_const _).mul (lensMap_analyticOn w hw).differentiableAt).mul
          (differentiableAt_const _))
    exact ((huC_diff.differentiableAt ((isOpen_domainC R).mem_nhds (hmemD w hw))).comp w
      hlens).differentiableWithinAt
  have hφ_ana : AnalyticOnNhd ℂ (fun w => uC (lensPoint R ξ θ w)) {w : ℂ | ‖w‖ < 1} :=
    hφ_diff.analyticOnNhd (isOpen_lt continuous_norm continuous_const)
  refine ⟨uC, fun n => (cauchyPowerSeries (fun w => uC (lensPoint R ξ θ w)) 0 (1 / 2 : ℝ) n) (fun _ => 1),
    huC_diff, huC_real, hφ_ana, fun w hw => disk_hasSum hφ_diff hw, ?_,
    fun s hs0 hs1 => disk_cauchy_bound hφ_diff hs0 hs1⟩
  intro r hr0 hr
  set ε := lensEps R ξ
  set d := rayDist R ξ θ
  have hε : 0 < ε := div_pos (sub_pos.mpr hξ) (by positivity)
  have hd : 0 < d := rayDist_pos hR hξ
  obtain ⟨hw0, hw1, hgw⟩ := lens_real_eq hε hd hr0 hr
  have hwnorm : ‖(lensInv ε r d : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hw0]; exact hw1
  have hhs := disk_hasSum hφ_diff hwnorm
  have hpt : lensPoint R ξ θ (lensInv ε r d : ℂ) = toC (ξ + r • θ) := by
    funext i
    simp only [lensPoint, toC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show lensEps R ξ = ε from rfl, show rayDist R ξ θ = d from rfl, hgw]
    push_cast
    have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp [hdne]
  rwa [hpt, huC_real (ξ + r • θ) (ray_inside hR hξ hθ hr0 hr)] at hhs

end Heat.Global.RayReach
