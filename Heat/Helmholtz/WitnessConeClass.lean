module

public import Heat.Helmholtz.WitnessConeMode

@[expose] public section

/-! Moving rank-one distance cones realize Class 5 on every nonempty open subset
of the upper half-space for every triple of distinct real eigenvalues and every c ≠ 0.
A fourth distinct eigenmode rules out both the invertible and fixed singular Hessian
branches, leaving strictly the moving rank-one branch. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace DistanceCone

open Heat.Weighted

private def cong (M₀ M₁ N₀ N₁ : ℝ) (g : Point) : Point :=
  ![M₀ ^ 2 * g 0 + 2 * M₀ * M₁ * g 1 + M₁ ^ 2 * g 2,
    M₀ * N₀ * g 0 + (M₀ * N₁ + M₁ * N₀) * g 1 + M₁ * N₁ * g 2,
    N₀ ^ 2 * g 0 + 2 * N₀ * N₁ * g 1 + N₁ ^ 2 * g 2]

private def congT (M₀ M₁ N₀ N₁ : ℝ) (v : Point) : Point :=
  ![M₀ ^ 2 * v 0 + M₀ * N₀ * v 1 + N₀ ^ 2 * v 2,
    2 * M₀ * M₁ * v 0 + (M₀ * N₁ + M₁ * N₀) * v 1 + 2 * N₀ * N₁ * v 2,
    M₁ ^ 2 * v 0 + M₁ * N₁ * v 1 + N₁ ^ 2 * v 2]

private lemma dot_cong (M₀ M₁ N₀ N₁ : ℝ) (v g : Point) :
    v ⬝ᵥ cong M₀ M₁ N₀ N₁ g = congT M₀ M₁ N₀ N₁ v ⬝ᵥ g := by
  simp only [dot₃, cong, congT, Matrix.cons_val]
  ring

private lemma gram_cong (c μ ν : ℝ) {p y : Point} (hy : y ∈ upper)
    (hH : H y = H p) (hq : q c y = q c p) :
    Flows.gram (mode c μ) (mode c ν) y =
      cong (profile μ (q c p)) (H p * deriv (profile μ) (q c p))
           (profile ν (q c p)) (H p * deriv (profile ν) (q c p))
           (Flows.gram H (q c) y) := by
  have ha := grad_comp c hy (smooth_profile μ (q c y))
  have hb := grad_comp c hy (smooth_profile ν (q c y))
  rw [hH, hq] at ha hb
  funext i
  fin_cases i
  · change gradient (fun x => H x * profile μ (q c x)) y ⬝ᵥ
      gradient (fun x => H x * profile μ (q c x)) y =
      profile μ (q c p) ^ 2 * (gradient H y ⬝ᵥ gradient H y) +
      2 * profile μ (q c p) * (H p * deriv (profile μ) (q c p)) *
        (gradient H y ⬝ᵥ gradient (q c) y) +
      (H p * deriv (profile μ) (q c p)) ^ 2 * (gradient (q c) y ⬝ᵥ gradient (q c) y)
    rw [ha]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (gradient (q c) y) (gradient H y)]
    ring
  · change gradient (fun x => H x * profile μ (q c x)) y ⬝ᵥ
      gradient (fun x => H x * profile ν (q c x)) y =
      profile μ (q c p) * profile ν (q c p) * (gradient H y ⬝ᵥ gradient H y) +
      (profile μ (q c p) * (H p * deriv (profile ν) (q c p)) +
        (H p * deriv (profile μ) (q c p)) * profile ν (q c p)) *
        (gradient H y ⬝ᵥ gradient (q c) y) +
      (H p * deriv (profile μ) (q c p)) * (H p * deriv (profile ν) (q c p)) *
        (gradient (q c) y ⬝ᵥ gradient (q c) y)
    rw [ha, hb]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (gradient (q c) y) (gradient H y)]
    ring
  · change gradient (fun x => H x * profile ν (q c x)) y ⬝ᵥ
      gradient (fun x => H x * profile ν (q c x)) y =
      profile ν (q c p) ^ 2 * (gradient H y ⬝ᵥ gradient H y) +
      2 * profile ν (q c p) * (H p * deriv (profile ν) (q c p)) *
        (gradient H y ⬝ᵥ gradient (q c) y) +
      (H p * deriv (profile ν) (q c p)) ^ 2 * (gradient (q c) y ⬝ᵥ gradient (q c) y)
    rw [hb]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (gradient (q c) y) (gradient H y)]
    ring

private lemma cong_cross_ne {M₀ M₁ N₀ N₁ s : ℝ}
    (hdet : M₀ * N₁ - M₁ * N₀ ≠ 0) (hs : s ≠ 0) :
    cong M₀ M₁ N₀ N₁ dVec ⨯₃ cong M₀ M₁ N₀ N₁ ![0, s, 0] ≠ 0 := by
  intro he
  have h0 := congrFun he 0
  have h2 := congrFun he 2
  rw [cross_apply] at h0 h2
  simp only [cong, dVec, Matrix.cons_val, Pi.zero_apply] at h0 h2
  have e0 : N₀ ^ 2 * (s * (M₀ * N₁ - M₁ * N₀)) = 0 := by linear_combination h0
  have e2 : M₀ ^ 2 * (s * (M₀ * N₁ - M₁ * N₀)) = 0 := by linear_combination h2
  have hsd : s * (M₀ * N₁ - M₁ * N₀) ≠ 0 := mul_ne_zero hs hdet
  have hN : N₀ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp e0).resolve_right hsd)
  have hM : M₀ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp e2).resolve_right hsd)
  apply hdet
  simp [hM, hN]

lemma arc_rank_ge_three {c μ ν : ℝ} (hc : c ≠ 0) {B : Set Point}
    (ho : IsOpen B) (hB : B ⊆ upper) {p : Point} (hp : p ∈ B) (hz : p 2 ≠ 0)
    (hw : wronskian (profile μ) (profile ν) (q c p) ≠ 0) :
    3 ≤ arcRank (mode c μ) (mode c ν) B p := by
  let M₀ := profile μ (q c p)
  let M₁ := H p * deriv (profile μ) (q c p)
  let N₀ := profile ν (q c p)
  let N₁ := H p * deriv (profile ν) (q c p)
  have hdet : M₀ * N₁ - M₁ * N₀ ≠ 0 := by
    have : M₀ * N₁ - M₁ * N₀ = H p * wronskian (profile μ) (profile ν) (q c p) := by
      unfold M₀ M₁ N₀ N₁ wronskian
      ring
    rw [this]
    exact mul_ne_zero (H_pos (hB hp)).ne' hw
  have hs : 2 * H p * c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (H_pos (hB hp)).ne') hc
  have hne : cong M₀ M₁ N₀ N₁ dVec ⨯₃ cong M₀ M₁ N₀ N₁ (eVec c p) ≠ 0 :=
    cong_cross_ne hdet hs
  obtain ⟨γ, hself, hγsmooth, hγ⟩ := local_parameter ho hp (smooth_H (hB hp))
    (smooth_q c (hB hp)) (smooth_r (hB hp)) (radius_det_q_ne c (hB hp) hz)
  have hγ_arc : ∀ᶠ t in 𝓝 (r p),
      γ t ∈ connectedComponentIn (fibre (mode c μ) (mode c ν) B p) p ∧
      γ t ∈ fibre H (q c) B p ∧ r (γ t) = t := by
    have hcont := (hγsmooth.eventually (by decide)).mono fun _ h => h.continuousAt
    have hfib : ∀ᶠ t in 𝓝 (r p), mode c μ (γ t) = mode c μ p ∧ mode c ν (γ t) = mode c ν p := by
      filter_upwards [hγ] with t ht
      have hm := connectedComponentIn_subset _ _ ht.1
      simp only [mode, hm.2.1, hm.2.2, and_self]
    have ha := curve_in_arc ho hp hself hcont hfib
    filter_upwards [ha, hγ] with t hta ht
    exact ⟨hta, connectedComponentIn_subset _ _ ht.1, ht.2⟩
  refine three_le_of_normals (mem_connectedComponentIn (self_mem_fibre hp _ _)) hne ?_
  intro v hv
  let w := congT M₀ M₁ N₀ N₁ v
  have he : ∀ᶠ t in 𝓝 (r p),
      1 / (2 * t ^ 3) * (w ⬝ᵥ dVec) + 1 / (2 * t) * (w ⬝ᵥ eVec c p) +
        (w ⬝ᵥ kVec c p - w ⬝ᵥ Flows.gram H (q c) p) = 0 := by
    filter_upwards [hγ_arc] with t ⟨hta, htf, htr⟩
    have hf := hv _ hta
    rw [gram_cong c μ ν (hB htf.1) htf.2.1 htf.2.2,
      gram_cong c μ ν (hB hp) rfl rfl, dot_cong, dot_cong] at hf
    rw [along_Hq hB htf, htr] at hf
    linear_combination hf
  obtain ⟨hd, he', _⟩ := reciprocal_unique (r_pos (hB hp)) he
  exact ⟨by rw [dot_cong]; exact hd, by rw [dot_cong]; exact he'⟩

lemma no_inverse_of_disc_zero {B : Set Point} {a b c : Scalar} {μ ν σ : ℝ}
    (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hr : RankCase B a b c 3) (hd : ∀ y ∈ B, Bivariate.discriminant (wedge a b y) = 0) :
    ¬ Branch.HasInverse B a b c := by
  intro hi
  obtain ⟨x, hx, F, h⟩ := hi
  obtain ⟨y, hy, hg, i, N, A, hp⟩ := Branch.touching ht ho hc hr hx
    (h.near (Reg.eigen_analytic ho ht.first _ hx) (Reg.eigen_analytic ho ht.second _ hx))
  obtain ⟨k, he⟩ := Branch.multiple (Branch.lift ho hy ht hp hg.1 hg.2.1)
  have hz : Bivariate.discriminant (k • wedge a b y) = 0 := by
    rw [Bivariate.discriminant_smul, hd _ hy, mul_zero]
  rw [← he, Bivariate.normal_steps hg.1] at hz
  simp only [Bivariate.discriminant, Matrix.cons_val,
    Bivariate.step_second _ _ hg.1] at hz
  apply hg.2.2
  unfold Null.detH
  linear_combination hz / 4

theorem classify {c μ ν σ : ℝ} (hc : c ≠ 0) (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ)
    {B : Set Point} (ho : IsOpen B) (hB : B ⊆ upper) (hpre : IsPreconnected B)
    (hu : B.Nonempty) (ht : Triple B (mode c μ) (mode c ν) (mode c σ) μ ν σ) :
    let a := mode c μ
    let b := mode c ν
    let d := mode c σ
    pairRank B a b = 3 ∧ pairRank B b d = 3 ∧ pairRank B d a = 3 ∧
    Belongs B a b d .three ∧
    ¬ Branch.HasInverse B a b d ∧
    ¬ Branch.SingularFixed B a b ∧
    Branch.Rotates B a b d ∧
    ∀ y ∈ B, Bivariate.discriminant (wedge a b y) = 0 := by
  intro a b d
  have hi : IndependentPairs B a b d :=
    ⟨active_modes c hd.1 ho hB hu, active_modes c hd.2.2 ho hB hu,
      active_modes c hd.2.1.symm ho hB hu⟩
  have hv : Varying B a b d :=
    ⟨nonconstant_mode c μ ho hB hu, nonconstant_mode c ν ho hB hu,
      nonconstant_mode c σ ho hB hu⟩
  have hgen : genericRank B a b d = 3 := by
    obtain ⟨p, hp, hz, hw⟩ := exists_vertical_avoid (c := c) (analytic_wronskian μ ν)
      (by rw [wronskian_zero]; exact div_ne_zero (sub_ne_zero.mpr hd.1.symm) (by norm_num)) ho hu
    have hge : 3 ≤ arcRank a b B p := arc_rank_ge_three hc ho hB hp hz hw
    have hle1 : arcRank a b B p ≤ genericRank B a b d :=
      rank_bound ht ho hp ((regular_modes c μ ν (hB hp) hz).mpr hw)
    have hle2 : genericRank B a b d ≤ 3 := nonconstant_bound ht ho hpre hv
    omega
  have hr1 : pairRank B a b = 3 := (active_rank ht ho hpre hi.1).trans hgen
  have ht2 : Triple B b d a ν σ μ :=
    ⟨⟨hd.2.2, hd.1.symm, hd.2.1.symm⟩, ht.second, ht.third, ht.first, fun p hp => by
      have hp' := ht.rank p hp
      have : ({gradient b p, gradient d p, gradient a p} : Set Point) =
          {gradient a p, gradient b p, gradient d p} := by ext; simp [or_comm, or_left_comm]
      unfold planeRank
      rw [this]
      exact hp'⟩
  have ht3 : Triple B d a b σ μ ν :=
    ⟨⟨hd.2.1.symm, hd.2.2.symm, hd.1⟩, ht.third, ht.first, ht.second, fun p hp => by
      have hp' := ht.rank p hp
      have : ({gradient d p, gradient a p, gradient b p} : Set Point) =
          {gradient a p, gradient b p, gradient d p} := by ext; simp [or_comm, or_left_comm]
      unfold planeRank
      rw [this]
      exact hp'⟩
  have hgen2 : genericRank B b d a = 3 := by
    have hp := rank_permutations ht ho hpre
    rw [← hp.2.2.1, hgen]
  have hgen3 : genericRank B d a b = 3 := by
    have hp := rank_permutations ht ho hpre
    rw [← hp.2.2.2.1, hgen]
  have hr2 : pairRank B b d = 3 := (active_rank ht2 ho hpre hi.2.1).trans hgen2
  have hr3 : pairRank B d a = 3 := (active_rank ht3 ho hpre hi.2.2).trans hgen3
  have hbel : Belongs B a b d .three := ⟨hv, hi, hgen⟩
  -- Pick a regular subball U ⊆ B so a fourth distinct eigenmode gives a global Triple on U.
  obtain ⟨p₀, hp₀, hz₀, hw₀⟩ := exists_vertical_avoid (c := c) (analytic_wronskian μ ν)
    (by rw [wronskian_zero]; exact div_ne_zero (sub_ne_zero.mpr hd.1.symm) (by norm_num)) ho hu
  let S₀ : Set Point :=
    (B ∩ {x | x 2 ≠ 0}) ∩ {x | wronskian (profile μ) (profile ν) (q c x) ≠ 0}
  have hS₀ : IsOpen S₀ :=
    isOpen_iff_mem_nhds.mpr fun x hx =>
      Filter.inter_mem
        (Filter.inter_mem (ho.mem_nhds hx.1.1)
          ((isOpen_ne.preimage (continuous_apply 2)).mem_nhds hx.1.2))
        (((analytic_wronskian μ ν (q c x)).comp (analytic_q c (hB hx.1.1))).continuousAt.eventually_ne hx.2)
  obtain ⟨R₀, hR₀, hsub₀⟩ := Taylor.room hS₀ ⟨⟨hp₀, hz₀⟩, hw₀⟩
  let U : Set Point := ball p₀ R₀
  have hUo : IsOpen U := open_ball p₀ R₀
  have hUp : IsPreconnected U := preconnected_ball p₀ R₀
  have hUn : U.Nonempty := ⟨p₀, mem_ball hR₀⟩
  have hUsub : U ⊆ B := fun y hy => (hsub₀ p₀ (mem_ball hR₀) hy).1.1
  have hUreg : ∀ y ∈ U, y 2 ≠ 0 ∧ wronskian (profile μ) (profile ν) (q c y) ≠ 0 :=
    fun y hy => ⟨(hsub₀ p₀ (mem_ball hR₀) hy).1.2, (hsub₀ p₀ (mem_ball hR₀) hy).2⟩
  have hUt : Triple U a b d μ ν σ := triple_of_regular c hd (hUsub.trans hB) hUreg
  have hUact : Active U a b := ⟨p₀, mem_ball hR₀, (regular_modes c μ ν (hB hp₀) hz₀).mpr hw₀⟩
  have hUge : 3 ≤ arcRank a b U p₀ := arc_rank_ge_three hc hUo (hUsub.trans hB) (mem_ball hR₀) hz₀ hw₀
  have hUv : Varying U a b d :=
    ⟨nonconstant_mode c μ hUo (hUsub.trans hB) hUn,
     nonconstant_mode c ν hUo (hUsub.trans hB) hUn,
     nonconstant_mode c σ hUo (hUsub.trans hB) hUn⟩
  have hUr : pairRank U a b = 3 := by
    have hle1 := rank_bound hUt hUo (mem_ball hR₀) ((regular_modes c μ ν (hB hp₀) hz₀).mpr hw₀)
    have hle2 := nonconstant_bound hUt hUo hUp hUv
    rw [active_rank hUt hUo hUp hUact]
    omega
  let τ : ℝ := |μ| + |ν| + |σ| + 1
  have hμτ : μ ≠ τ := by
    intro h; linarith [le_abs_self μ, abs_nonneg ν, abs_nonneg σ]
  have hντ : ν ≠ τ := by
    intro h; linarith [le_abs_self ν, abs_nonneg μ, abs_nonneg σ]
  have hστ : σ ≠ τ := by
    intro h; linarith [le_abs_self σ, abs_nonneg μ, abs_nonneg ν]
  have h4 : Triple U a b (mode c τ) μ ν τ := triple_of_regular c ⟨hd.1, hμτ, hντ⟩ (hUsub.trans hB) hUreg
  have h4nc : ¬ Constant U (mode c τ) := nonconstant_mode c τ hUo (hUsub.trans hB) hUn
  have hUdisc : ∀ y ∈ U, Bivariate.discriminant (wedge a b y) = 0 := by
    intro y hy
    by_contra hn
    exact hστ (Fiber.unique_third hUt h4 hUo hUp hUr hUv.2.2 h4nc ⟨y, hy, hn⟩).1
  have hdisc : ∀ y ∈ B, Bivariate.discriminant (wedge a b y) = 0 := by
    have ha := Reg.eigen_analytic ho ht.first
    have hb := Reg.eigen_analytic ho ht.second
    have hda : AnalyticOnNhd ℝ (fun y => Bivariate.discriminant (wedge a b y)) B := by
      intro x hx
      have hw := anaWedge (ha x hx) (hb x hx)
      exact ((analyticAt_const.mul (anaCoord hw 0)).mul (anaCoord hw 2)).sub
        ((anaCoord hw 1).pow 2)
    exact fun y hy => hda.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hp₀
      ((hUo.eventually_mem (mem_ball hR₀)).mono hUdisc) hy
  have hnoinv : ¬ Branch.HasInverse B a b d := no_inverse_of_disc_zero ho hpre ht hbel hdisc
  have hnofix : ¬ Branch.SingularFixed B a b := by
    intro hf
    have hUfix : Fiber.Singular.FixedNormal U a b := by
      obtain ⟨v, hv'⟩ := hf.1
      exact ⟨v, fun x hx => hv' x (hUsub hx)⟩
    have hUi := active_modes c hd.2.2 hUo (hUsub.trans hB) hUn
    have hUi2 := active_modes c hd.2.1.symm hUo (hUsub.trans hB) hUn
    obtain ⟨x, hx, hx'⟩ := hUi2
    exact hστ (Fiber.Singular.fixed_completion hUt h4 hUo hUp hUr hUv.2.2 h4nc
      ⟨x, hx, regular_swap hx'⟩ hUi hUfix).1
  have hrot : Branch.Rotates B a b d := by
    by_contra hnr
    exact hnofix (Branch.fixed_of_remaining ht ho hpre hbel hnoinv hnr)
  exact ⟨hr1, hr2, hr3, hbel, hnoinv, hnofix, hrot, hdisc⟩

theorem balls {c μ ν σ : ℝ} (hc : c ≠ 0) (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ)
    {B : Set Point} (ho : IsOpen B) (hB : B ⊆ upper) (hu : B.Nonempty) :
    let a := mode c μ
    let b := mode c ν
    let d := mode c σ
    ∃ p R, 0 < R ∧ ball p R ⊆ B ∧
      (∀ y ∈ ball p R, y 2 ≠ 0 ∧ 0 < q c y ∧ regular a b y ∧ regular b d y ∧ regular d a y) ∧
      Triple (ball p R) a b d μ ν σ ∧
      pairRank (ball p R) a b = 3 ∧
      Belongs (ball p R) a b d .three ∧
      ¬ Branch.HasInverse (ball p R) a b d ∧
      ¬ Branch.SingularFixed (ball p R) a b ∧
      Branch.Rotates (ball p R) a b d ∧
      ∀ y ∈ ball p R, Bivariate.discriminant (wedge a b y) = 0 := by
  intro a b d
  obtain ⟨p, hp, hz, h1, h2, h3⟩ := exists_all_regular c hd ho hB hu
  have hreg_open {f g : Scalar} (hf : ∀ x ∈ B, AnalyticAt ℝ f x)
      (hg : ∀ x ∈ B, AnalyticAt ℝ g x) : IsOpen (B ∩ {x | regular f g x}) :=
    isOpen_iff_mem_nhds.mpr fun x hx =>
      Filter.inter_mem (ho.mem_nhds hx.1)
        ((anaTangent (hf x hx.1) (hg x hx.1)).continuousAt.eventually_ne hx.2)
  have hana_a : ∀ x ∈ B, AnalyticAt ℝ a x := fun x hx => analytic_mode c μ (hB hx)
  have hana_b : ∀ x ∈ B, AnalyticAt ℝ b x := fun x hx => analytic_mode c ν (hB hx)
  have hana_d : ∀ x ∈ B, AnalyticAt ℝ d x := fun x hx => analytic_mode c σ (hB hx)
  let S : Set Point :=
    ((B ∩ {x | regular a b x}) ∩ (B ∩ {x | regular b d x})) ∩
    ((B ∩ {x | regular d a x}) ∩ {x | x 2 ≠ 0})
  have hS : IsOpen S :=
    ((hreg_open hana_a hana_b).inter (hreg_open hana_b hana_d)).inter
      ((hreg_open hana_d hana_a).inter (isOpen_ne.preimage (continuous_apply 2)))
  obtain ⟨R, hR, hsub⟩ := Taylor.room hS (show p ∈ S from ⟨⟨⟨hp, h1⟩, ⟨hp, h2⟩⟩, ⟨⟨hp, h3⟩, hz⟩⟩)
  have hball : ball p R ⊆ B := fun y hy => ((hsub p (mem_ball hR) hy).1.1.1)
  have hall : ∀ y ∈ ball p R,
      y 2 ≠ 0 ∧ 0 < q c y ∧ regular a b y ∧ regular b d y ∧ regular d a y := by
    intro y hy
    have hmem := hsub p (mem_ball hR) hy
    exact ⟨hmem.2.2, q_pos c hmem.2.2, hmem.1.1.2, hmem.1.2.2, hmem.2.1.2⟩
  have ht : Triple (ball p R) a b d μ ν σ :=
    triple_of_regular c hd (hball.trans hB) fun y hy =>
      ⟨(hall y hy).1, (regular_modes c μ ν (hB (hball hy)) (hall y hy).1).mp (hall y hy).2.2.1⟩
  obtain ⟨hr1, _, _, hbel, hnoinv, hnofix, hrot, hdisc⟩ :=
    classify hc hd (open_ball p R) (hball.trans hB) (preconnected_ball p R) ⟨p, mem_ball hR⟩ ht
  exact ⟨p, R, hR, hball, hall, ht, hr1, hbel, hnoinv, hnofix, hrot, hdisc⟩

end DistanceCone

end Heat.Helmholtz.Witness
