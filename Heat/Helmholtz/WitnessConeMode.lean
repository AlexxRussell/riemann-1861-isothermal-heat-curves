module

public import Heat.Helmholtz.WitnessConeGram

@[expose] public section

/-! Eigenmodes H f_μ(q) for the circular distance-squared label q = (r - c)^2 + z^2.
Every triple of distinct real eigenvalues yields a real-analytic Helmholtz triple
on all of the upper half-space, with regular pairs wherever z ≠ 0 and W(f_μ, f_ν)(q) ≠ 0. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace DistanceCone

open Heat.Weighted

def mode (c μ : ℝ) (p : Point) : ℝ := H p * profile μ (q c p)

lemma analytic_mode (c μ : ℝ) {p : Point} (hp : p ∈ upper) :
    AnalyticAt ℝ (mode c μ) p :=
  (analytic_H hp).mul ((analytic_profile μ (q c p)).comp (analytic_q c hp))

lemma smooth_mode (c μ : ℝ) {p : Point} (hp : p ∈ upper) :
    ContDiffAt ℝ 2 (mode c μ) p :=
  (smooth_H hp).mul ((smooth_profile μ (q c p)).comp p (smooth_q c hp))

lemma grad_comp (c : ℝ) {f : ℝ → ℝ} {p : Point} (hp : p ∈ upper)
    (hf : ContDiffAt ℝ 2 f (q c p)) :
    gradient (fun x => H x * f (q c x)) p =
      f (q c p) • gradient H p + (H p * deriv f (q c p)) • gradient (q c) p := by
  have h₁ := (smooth_H hp).differentiableAt (by decide)
  have h₂ := (smooth_q c hp).differentiableAt (by decide)
  have h₃ := hf.differentiableAt (by decide)
  change gradient (fun x => H x * (f ∘ q c) x) p = _
  rw [grad_mul h₁ (h₃.comp p h₂), grad_scalar h₂ h₃, smul_smul]
  rfl

lemma lap_comp (c : ℝ) {f : ℝ → ℝ} {p : Point} (hp : p ∈ upper)
    (hf : ContDiffAt ℝ 2 f (q c p)) :
    laplacian (fun x => H x * f (q c x)) p =
      4 * H p * (q c p * deriv (deriv f) (q c p) + deriv f (q c p)) := by
  have hq := smooth_q c hp
  have hF := hf.comp p hq
  change laplacian (fun x => H x * (f ∘ q c) x) p = _
  rw [lap_mul (smooth_H hp) hF, harmonic_H hp, lap_scalar hq hf,
    grad_scalar (hq.differentiableAt (by decide)) (hf.differentiableAt (by decide)),
    dotProduct_smul, smul_eq_mul, Hq c hp, norm_q c hp, lap_q c hp]
  have hr := (r_pos hp).ne'
  field_simp
  ring

lemma eigen_mode (c μ : ℝ) {B : Set Point} (hB : B ⊆ upper) :
    EigenOn B (mode c μ) μ := by
  refine ⟨fun p hp => (smooth_mode c μ (hB hp)).contDiffWithinAt, fun p hp => ?_⟩
  rw [show mode c μ = fun x => H x * profile μ (q c x) from rfl,
    lap_comp c (hB hp) (smooth_profile μ (q c p))]
  linarith [congrArg (H p * ·) (ode_profile μ (q c p))]

lemma regular_modes (c μ ν : ℝ) {p : Point} (hp : p ∈ upper) (hz : p 2 ≠ 0) :
    regular (mode c μ) (mode c ν) p ↔ wronskian (profile μ) (profile ν) (q c p) ≠ 0 := by
  rw [show mode c μ = fun x => H x * profile μ (q c x) from rfl,
    show mode c ν = fun x => H x * profile ν (q c x) from rfl,
    regular_transform (grad_comp c hp (smooth_profile μ (q c p)))
      (grad_comp c hp (smooth_profile ν (q c p))), and_iff_left (regular_Hq c hp hz)]
  have he : profile μ (q c p) * (H p * deriv (profile ν) (q c p)) -
      H p * deriv (profile μ) (q c p) * profile ν (q c p) =
      H p * wronskian (profile μ) (profile ν) (q c p) := by
    unfold wronskian
    ring
  rw [he, ne_eq, mul_eq_zero, or_iff_right (H_pos hp).ne']

lemma plane_modes_of_regular (c μ ν σ : ℝ) {p : Point} (hp : p ∈ upper) (hz : p 2 ≠ 0)
    (hw : wronskian (profile μ) (profile ν) (q c p) ≠ 0) :
    planeRank (mode c μ) (mode c ν) (mode c σ) p := by
  have h1 := grad_comp c hp (smooth_profile μ (q c p))
  have h2 := grad_comp c hp (smooth_profile ν (q c p))
  have h3 := grad_comp c hp (smooth_profile σ (q c p))
  have hreg : regular (mode c μ) (mode c ν) p := (regular_modes c μ ν hp hz).mpr hw
  let r₀ := wronskian (profile σ) (profile ν) (q c p) / wronskian (profile μ) (profile ν) (q c p)
  let s₀ := wronskian (profile μ) (profile σ) (q c p) / wronskian (profile μ) (profile ν) (q c p)
  refine plane_of_regular hreg (r := r₀) (s := s₀) ?_
  rw [show mode c μ = fun x => H x * profile μ (q c x) from rfl,
    show mode c ν = fun x => H x * profile ν (q c x) from rfl,
    show mode c σ = fun x => H x * profile σ (q c x) from rfl, h1, h2, h3]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r₀, s₀]
  have hD : wronskian (profile μ) (profile ν) (q c p) ≠ 0 := hw
  field_simp [hD]
  unfold wronskian
  ring

theorem triple_of_regular (c : ℝ) {μ ν σ : ℝ} (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ)
    {B : Set Point} (hB : B ⊆ upper)
    (hreg : ∀ p ∈ B, p 2 ≠ 0 ∧ wronskian (profile μ) (profile ν) (q c p) ≠ 0) :
    Triple B (mode c μ) (mode c ν) (mode c σ) μ ν σ :=
  ⟨hd, eigen_mode c μ hB, eigen_mode c ν hB, eigen_mode c σ hB,
    fun p hp => plane_modes_of_regular c μ ν σ (hB hp) (hreg p hp).1 (hreg p hp).2⟩

lemma exists_vertical_avoid {c : ℝ} {φ : ℝ → ℝ} (ha : ∀ t, AnalyticAt ℝ φ t)
    (h0 : φ 0 ≠ 0) {B : Set Point} (ho : IsOpen B) (hu : B.Nonempty) :
    ∃ p ∈ B, p 2 ≠ 0 ∧ φ (q c p) ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho p₀ hp₀
  have shift_mem {t : ℝ} (ht : |t| < ε) : p₀ + t • ![0, 0, 1] ∈ B := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    fin_cases i <;> simp [Matrix.cons_val, hε, ht]
  let z₀ : ℝ := if p₀ 2 = 0 then ε / 2 else 0
  have hz₀ : |z₀| < ε := by
    unfold z₀
    split_ifs
    · rw [abs_of_pos (half_pos hε)]; linarith
    · simpa using hε
  let p₁ : Point := p₀ + z₀ • ![0, 0, 1]
  have hp₁ : p₁ ∈ B := shift_mem hz₀
  have h1z : p₁ 2 ≠ 0 := by
    unfold p₁ z₀
    split_ifs with h
    · simp [h]; linarith
    · simpa using h
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp ho p₁ hp₁
  let δ : ℝ := min (ε₁ / 2) (|p₁ 2| / 2)
  have hδ : 0 < δ := lt_min (by linarith) (div_pos (abs_pos.mpr h1z) two_pos)
  let sgn : ℝ := if 0 < p₁ 2 then 1 else -1
  let line : ℝ → Point := fun t => p₁ + (sgn * t) • ![0, 0, 1]
  have hmem {t : ℝ} (ht : t ∈ Icc 0 δ) : line t ∈ B ∧ (line t) 2 ≠ 0 := by
    have hst : |sgn * t| = t := by
      rw [abs_mul, abs_of_nonneg ht.1]
      unfold sgn; split <;> norm_num
    have hlt : |sgn * t| < ε₁ := by
      rw [hst]
      exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    refine ⟨hball₁ ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hε₁]
      intro i
      rw [Real.dist_eq]
      fin_cases i
      · show |line t 0 - p₁ 0| < ε₁
        rw [show line t 0 = p₁ 0 from by simp [line]; rfl, sub_self, abs_zero]
        exact hε₁
      · show |line t 1 - p₁ 1| < ε₁
        rw [show line t 1 = p₁ 1 from by simp [line]; rfl, sub_self, abs_zero]
        exact hε₁
      · show |line t 2 - p₁ 2| < ε₁
        rw [show line t 2 = p₁ 2 + sgn * t from by simp [line]; rfl, add_sub_cancel_left]
        exact hlt
    · have hle : t ≤ |p₁ 2| / 2 := ht.2.trans (min_le_right _ _)
      simp only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, mul_one]
      unfold sgn
      split_ifs with hp
      · linarith [ht.1]
      · have hneg : p₁ 2 < 0 := lt_of_le_of_ne (not_lt.mp hp) h1z
        have := abs_of_neg hneg
        linarith [ht.1]
  have hqline (t : ℝ) : q c (line t) = (r p₁ - c) ^ 2 + (p₁ 2 + sgn * t) ^ 2 := by
    have hr : r (line t) = r p₁ := by
      unfold r line
      simp
    simp only [q, hr, line, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val,
      mul_one]
  have hqlt : q c (line 0) < q c (line δ) := by
    rw [hqline 0, hqline δ]
    unfold sgn
    split_ifs with hp
    · nlinarith [hδ, hp]
    · have hneg : p₁ 2 < 0 := lt_of_le_of_ne (not_lt.mp hp) h1z
      nlinarith [hδ, hneg]
  obtain ⟨u, huI, hφu⟩ := nonzero_of_analytic ha h0 isOpen_Ioo (nonempty_Ioo.mpr hqlt)
  have hcont : ContinuousOn (fun t => q c (line t)) (Icc 0 δ) := by
    rw [show (fun t => q c (line t)) =
      fun t => (r p₁ - c) ^ 2 + (p₁ 2 + sgn * t) ^ 2 from funext hqline]
    fun_prop
  obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc hδ.le hcont (Ioo_subset_Icc_self huI)
  dsimp only at hqt
  refine ⟨line t, (hmem ht).1, (hmem ht).2, ?_⟩
  rw [hqt]
  exact hφu

lemma active_modes (c : ℝ) {μ ν : ℝ} (hd : μ ≠ ν) {B : Set Point}
    (ho : IsOpen B) (hB : B ⊆ upper) (hu : B.Nonempty) :
    Active B (mode c μ) (mode c ν) := by
  obtain ⟨p, hp, hz, hw⟩ := exists_vertical_avoid (c := c) (analytic_wronskian μ ν)
    (by rw [wronskian_zero]; exact div_ne_zero (sub_ne_zero.mpr hd.symm) (by norm_num)) ho hu
  exact ⟨p, hp, (regular_modes c μ ν (hB hp) hz).mpr hw⟩

lemma nonconstant_mode (c μ : ℝ) {B : Set Point}
    (ho : IsOpen B) (hB : B ⊆ upper) (hu : B.Nonempty) :
    ¬ Constant B (mode c μ) := by
  obtain ⟨p, hp, hz, hf⟩ := exists_vertical_avoid (c := c) (analytic_profile μ)
    (by rw [profile_zero]; norm_num) ho hu
  apply varies_at ho hp
  intro hgrad
  rw [show mode c μ = fun x => H x * profile μ (q c x) from rfl,
    grad_comp c (hB hp) (smooth_profile μ (q c p))] at hgrad
  apply regular_Hq c (hB hp) hz
  have hcross := congrArg (· ⨯₃ gradient (q c) p) hgrad
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    cross_self, smul_zero, add_zero, map_zero, LinearMap.zero_apply] at hcross
  exact (smul_eq_zero.mp hcross).resolve_left hf

lemma exists_all_regular (c : ℝ) {μ ν σ : ℝ} (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ)
    {B : Set Point} (ho : IsOpen B) (hB : B ⊆ upper) (hu : B.Nonempty) :
    ∃ p ∈ B, p 2 ≠ 0 ∧ regular (mode c μ) (mode c ν) p ∧
      regular (mode c ν) (mode c σ) p ∧ regular (mode c σ) (mode c μ) p := by
  let φ := fun t => wronskian (profile μ) (profile ν) t *
    wronskian (profile ν) (profile σ) t * wronskian (profile σ) (profile μ) t
  have ha : ∀ t, AnalyticAt ℝ φ t := fun t =>
    ((analytic_wronskian μ ν t).mul (analytic_wronskian ν σ t)).mul
      (analytic_wronskian σ μ t)
  have h0 : φ 0 ≠ 0 := by
    simp only [φ, wronskian_zero]
    exact mul_ne_zero (mul_ne_zero
      (div_ne_zero (sub_ne_zero.mpr hd.1.symm) (by norm_num))
      (div_ne_zero (sub_ne_zero.mpr hd.2.2.symm) (by norm_num)))
      (div_ne_zero (sub_ne_zero.mpr hd.2.1) (by norm_num))
  obtain ⟨p, hp, hz, hφ⟩ := exists_vertical_avoid (c := c) ha h0 ho hu
  simp only [φ, mul_ne_zero_iff] at hφ
  exact ⟨p, hp, hz,
    (regular_modes c μ ν (hB hp) hz).mpr hφ.1.1,
    (regular_modes c ν σ (hB hp) hz).mpr hφ.1.2,
    (regular_modes c σ μ (hB hp) hz).mpr hφ.2⟩

end DistanceCone

end Heat.Helmholtz.Witness
