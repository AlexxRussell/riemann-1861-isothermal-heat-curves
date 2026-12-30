module

public import Heat.Flows.FirstIntegralBound
public import Heat.Flows.Reduction
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real BigOperators Finset Filter Set Matrix
open scoped Topology

namespace FirstIntegral

lemma hasSum_group_antidiag {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    HasSum (fun n : ℕ => ∑ i ∈ range (n + 1), f (i, n - i)) (∑' p : ℕ × ℕ, f p) := by
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    ⟨fun ⟨n,i⟩ => (i.val, n - i.val),
      fun ⟨a,b⟩ => ⟨a + b, ⟨a, by omega⟩⟩,
      fun ⟨n,⟨i,hi⟩⟩ => Sigma.ext (by dsimp; omega)
        ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl),
      fun ⟨a,b⟩ => Prod.ext rfl (by dsimp; omega)⟩
  have hs := ((Equiv.hasSum_iff e).mpr hf.hasSum).sigma fun n => hasSum_fintype _
  refine hs.congr_fun fun n => ?_
  change ∑ i ∈ range (n + 1), f (i, n - i) = ∑ i : Fin (n + 1), f (i.val, n - i.val)
  exact (Fin.sum_univ_eq_sum_range (fun i => f (i, n - i)) (n + 1)).symm

private lemma fin_pair_heq {a b c d : ℕ} (h1 : a = c) (h2 : b = d)
    (x : Fin a × Fin b) (y : Fin c × Fin d)
    (hx : x.1.val = y.1.val) (hy : x.2.val = y.2.val) : x ≍ y := by
  subst h1; subst h2; exact heq_of_eq (Prod.ext (Fin.ext hx) (Fin.ext hy))

lemma hasSum_group_pair {F : (ℕ × ℕ) × (ℕ × ℕ) → ℝ} (hF : Summable F) :
    HasSum (fun mn : ℕ × ℕ => ∑ i ∈ range (mn.1 + 1), ∑ j ∈ range (mn.2 + 1),
      F ((i, j), (mn.1 - i, mn.2 - j))) (∑' z, F z) := by
  let e1 : (Σ mn : ℕ × ℕ, Fin (mn.1 + 1) × Fin (mn.2 + 1)) ≃ (ℕ × ℕ) × (ℕ × ℕ) :=
    ⟨fun ⟨⟨m,n⟩,⟨i,j⟩⟩ => ((i.val, j.val), (m - i.val, n - j.val)),
     fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ⟨(a + c, b + d), (⟨a, by omega⟩, ⟨b, by omega⟩)⟩,
     fun ⟨⟨m,n⟩,⟨⟨i,hi⟩,⟨j,hj⟩⟩⟩ =>
       Sigma.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))
         (fin_pair_heq (by dsimp; omega) (by dsimp; omega) _ _ rfl rfl),
     fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => Prod.ext (Prod.ext rfl rfl) (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
  have hs := ((Equiv.hasSum_iff e1).mpr hF.hasSum).sigma fun _ => hasSum_fintype _
  refine hs.congr_fun fun ⟨m,n⟩ => ?_
  change ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1), F ((i, j), (m - i, n - j)) =
    ∑ ij : Fin (m + 1) × Fin (n + 1), F ((ij.1.val, ij.2.val), (m - ij.1.val, n - ij.2.val))
  rw [Fintype.sum_prod_type]
  trans ∑ i : Fin (m + 1), ∑ j ∈ range (n + 1), F ((i.val, j), (m - i.val, n - j))
  · exact (Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (n + 1), F ((i, j), (m - i, n - j))) (m + 1)).symm
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact (Fin.sum_univ_eq_sum_range (fun j => F ((i.val, j), (m - i.val, n - j))) (n + 1)).symm

lemma summable_succ_mul_pow {a : ℝ} (ha : 0 ≤ a) (h : a < 1) :
    Summable (fun n : ℕ => (n + 1 : ℝ) * a ^ n) := by
  have hg := summable_geometric_of_lt_one ha h
  have hprod : Summable (fun p : ℕ × ℕ => a ^ p.1 * a ^ p.2) :=
    hg.mul_of_nonneg hg (fun _ => pow_nonneg ha _) (fun _ => pow_nonneg ha _)
  refine (hasSum_group_antidiag hprod).summable.congr fun n => ?_
  have hterm (i) (hi : i ∈ range (n + 1)) : a ^ i * a ^ (n - i) = a ^ n := by
    rw [← pow_add,Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [Finset.sum_congr rfl hterm,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast; rfl

def proj (j : Fin 2) : Labels →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j

def monomial (k i : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin k => Labels) ℝ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)).compContinuousLinearMap
    (fun m => if m.val < i then proj 0 else proj 1)

lemma monomial_apply (k i : ℕ) (hi : i ≤ k) (q : Labels) :
    monomial k i (fun _ => q) = q 0 ^ i * q 1 ^ (k - i) := by
  have hstep : monomial k i (fun _ => q) = ∏ m : Fin k, if m.val < i then q 0 else q 1 := by
    simp only [monomial,ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply,smul_eq_mul,mul_one]
    refine Finset.prod_congr rfl fun m _ => ?_
    split_ifs <;> rfl
  rw [hstep,Finset.prod_ite,Finset.prod_const,Finset.prod_const]
  have hcard1 : (Finset.univ.filter (fun m : Fin k => m.val < i)).card = i := by
    have heq : (Finset.univ.filter (fun m : Fin k => m.val < i)).image Fin.val = range i := by
      ext m; simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range]
      exact ⟨fun ⟨a,ha,he⟩ => he ▸ ha,fun hm => ⟨⟨m,lt_of_lt_of_le hm hi⟩,hm,rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective,heq,Finset.card_range]
  have hcard2 : (Finset.univ.filter (fun m : Fin k => ¬ m.val < i)).card = k - i := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun m : Fin k => m.val < i)
    simp only [Finset.card_univ,Fintype.card_fin] at this
    omega
  rw [hcard1,hcard2]

lemma monomial_norm_le (k i : ℕ) : ‖monomial k i‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  rw [one_mul]
  have hstep : ‖monomial k i v‖ = ∏ m : Fin k, ‖if m.val < i then v m 0 else v m 1‖ := by
    simp only [monomial,ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply,smul_eq_mul,mul_one,Real.norm_eq_abs,Finset.abs_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    split_ifs <;> rfl
  rw [hstep]
  gcongr with m
  split_ifs
  · exact norm_le_pi_norm (v m) 0
  · exact norm_le_pi_norm (v m) 1

lemma norm_e1 : ‖e₁‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k; fin_cases k <;> simp [e₁]
  · simpa [e₁] using norm_le_pi_norm e₁ 0

lemma norm_e2 : ‖e₂‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k; fin_cases k <;> simp [e₂]
  · simpa [e₂] using norm_le_pi_norm e₂ 1

lemma extract_series {α : Labels → ℝ} {q₀ : Labels} (hα : AnalyticAt ℝ α q₀) :
    ∃ (M S : ℝ) (d : ℕ → ℕ → ℝ), 1 ≤ M ∧ 0 < S ∧
      (∀ i j, |d i j| ≤ M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) ∧
      (∀ q : Labels, ‖q‖ < 1 →
        HasSum (fun p : ℕ × ℕ => d p.1 p.2 * q 0 ^ p.1 * q 1 ^ p.2) (α (q₀ + S⁻¹ • q))) := by
  obtain ⟨p,r,hp⟩ := hα
  have hr_pos : 0 < p.radius := lt_of_lt_of_le hp.r_pos hp.r_le
  obtain ⟨r₀,hr₀_pos,hr₀_lt⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < min r p.radius := by
    have hm : 0 < min r p.radius := lt_min hp.r_pos hr_pos
    cases h : min r p.radius with
    | top => exact ⟨1,zero_lt_one,ENNReal.ofReal_lt_top⟩
    | coe s =>
      have hs : 0 < (s : ℝ) := by exact_mod_cast (h ▸ hm)
      refine ⟨(s : ℝ) / 2,by positivity,?_⟩
      rw [ENNReal.ofReal_lt_coe_iff (by positivity)]
      exact half_lt_self hs
  have hlt_r : ENNReal.ofReal r₀ < r := lt_of_lt_of_le hr₀_lt (min_le_left _ _)
  have hlt_rad : ENNReal.ofReal r₀ < p.radius := lt_of_lt_of_le hr₀_lt (min_le_right _ _)
  have hsum : Summable (fun n : ℕ => ‖p n‖ * r₀ ^ n) := by
    have h := p.summable_norm_mul_pow (r := r₀.toNNReal)
      (by simpa [ENNReal.ofReal] using hlt_rad)
    simpa [Real.coe_toNNReal r₀ hr₀_pos.le] using h
  obtain ⟨B,hB⟩ := hsum.tendsto_atTop_zero.bddAbove_range
  let M : ℝ := max 1 B
  have hM1 : 1 ≤ M := le_max_left _ _
  have hp_bound (n : ℕ) : ‖p n‖ ≤ M * r₀⁻¹ ^ n := by
    have hn : ‖p n‖ * r₀ ^ n ≤ M := (hB (Set.mem_range_self n)).trans (le_max_right _ _)
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hr₀_pos n)]
    exact hn
  let S : ℝ := 4 / r₀
  have hS_pos : 0 < S := by positivity
  let d (i j : ℕ) : ℝ := S⁻¹ ^ (i + j) *
    ∑ s ∈ (Finset.univ : Finset (Fin (i + j))).powersetCard i,
      p (i + j) (fun k => if k ∈ s then e₁ else e₂)
  have hd_bound (i j : ℕ) : |d i j| ≤ M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j := by
    rw [show d i j = _ from rfl,abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hS_pos.le) _)]
    have hcard : ((Finset.univ : Finset (Fin (i + j))).powersetCard i).card ≤ 2 ^ (i + j) := by
      rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      exact (Finset.single_le_sum (f := fun k => Nat.choose (i + j) k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose _)
    have hterm (s : Finset (Fin (i + j))) :
        |p (i + j) (fun k => if k ∈ s then e₁ else e₂)| ≤ ‖p (i + j)‖ := by
      refine (p (i + j) |>.le_opNorm _).trans_eq ?_
      have : ∀ k : Fin (i + j), ‖if k ∈ s then e₁ else e₂‖ = 1 := by
        intro k; split_ifs
        · exact norm_e1
        · exact norm_e2
      simp [this]
    have hsum_le : |∑ s ∈ (Finset.univ : Finset (Fin (i + j))).powersetCard i,
        p (i + j) (fun k => if k ∈ s then e₁ else e₂)| ≤ (2 : ℝ) ^ (i + j) * ‖p (i + j)‖ := by
      calc _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin (i + j))).powersetCard i,
                |p (i + j) (fun k => if k ∈ s then e₁ else e₂)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin (i + j))).powersetCard i, ‖p (i + j)‖ :=
            Finset.sum_le_sum fun s _ => hterm s
        _ = ((Finset.univ : Finset (Fin (i + j))).powersetCard i).card * ‖p (i + j)‖ := by simp
        _ ≤ (2 : ℝ) ^ (i + j) * ‖p (i + j)‖ := by gcongr; exact_mod_cast hcard
    calc S⁻¹ ^ (i + j) * |∑ s ∈ _, p (i + j) (fun k => if k ∈ s then e₁ else e₂)|
        ≤ S⁻¹ ^ (i + j) * ((2 : ℝ) ^ (i + j) * (M * r₀⁻¹ ^ (i + j))) := by
          gcongr; exact hsum_le.trans (mul_le_mul_of_nonneg_left (hp_bound _) (by positivity))
      _ = M * (S⁻¹ * 2 * r₀⁻¹) ^ (i + j) := by rw [mul_pow,mul_pow]; ring
      _ = M * (1 / 2 : ℝ) ^ (i + j) := by
          congr 2; unfold S; have := hr₀_pos.ne'; field_simp; ring
      _ = M * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j := by rw [pow_add]; ring
  have hd_sum (q : Labels) (hq : ‖q‖ < 1) :
      HasSum (fun ab : ℕ × ℕ => d ab.1 ab.2 * q 0 ^ ab.1 * q 1 ^ ab.2) (α (q₀ + S⁻¹ • q)) := by
    have hnorm_scaled : ‖S⁻¹ • q‖ < r₀ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hS_pos)]
      have hSr : S⁻¹ = r₀ / 4 := by unfold S; field_simp
      rw [hSr]; nlinarith
    have hmem : S⁻¹ • q ∈ Metric.eball 0 r := by
      rw [Metric.mem_eball,edist_zero_right]
      refine lt_of_lt_of_le ?_ hlt_r.le
      rw [eNorm_eq_nnNorm,← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr hnorm_scaled
    have horig : HasSum (fun n : ℕ => p n (fun _ => S⁻¹ • q)) (α (q₀ + S⁻¹ • q)) := hp.hasSum hmem
    have hsm : Summable (fun ab : ℕ × ℕ => d ab.1 ab.2 * q 0 ^ ab.1 * q 1 ^ ab.2) := by
      refine Summable.of_norm_bounded (g := fun ab : ℕ × ℕ => M * ((1 / 2 : ℝ) ^ ab.1 * (1 / 2 : ℝ) ^ ab.2))
        (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_of_nonneg
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))
          (fun _ => by positivity) (fun _ => by positivity)).mul_left M) fun ab => ?_
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_pow]
      have h0 : |q 0| ≤ 1 := (norm_le_pi_norm q 0).trans hq.le
      have h1 : |q 1| ≤ 1 := (norm_le_pi_norm q 1).trans hq.le
      calc |d ab.1 ab.2| * |q 0| ^ ab.1 * |q 1| ^ ab.2
          ≤ (M * (1 / 2 : ℝ) ^ ab.1 * (1 / 2 : ℝ) ^ ab.2) * 1 * 1 := by
            gcongr; exact hd_bound _ _; exact pow_le_one₀ (abs_nonneg _) h0
            exact pow_le_one₀ (abs_nonneg _) h1
        _ = M * ((1 / 2 : ℝ) ^ ab.1 * (1 / 2 : ℝ) ^ ab.2) := by ring
    have hterm_eq (n : ℕ) :
        ∑ i ∈ range (n + 1), d i (n - i) * q 0 ^ i * q 1 ^ (n - i) = p n (fun _ => S⁻¹ • q) := by
      symm
      have hq_decomp : q = q 0 • e₁ + q 1 • e₂ := by ext k; fin_cases k <;> simp [e₁,e₂]
      have hadd := (p n).map_add_univ (fun _ : Fin n => q 0 • e₁) (fun _ : Fin n => q 1 • e₂)
      have hsmul := (p n).map_smul_univ (fun _ : Fin n => S⁻¹) (fun _ : Fin n => q)
      rw [hsmul,Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      have harg : (fun _ : Fin n => q) = (fun _ => q 0 • e₁) + (fun _ => q 1 • e₂) := by
        funext _; exact hq_decomp
      rw [harg,hadd]
      have hpart (s : Finset (Fin n)) :
          p n (s.piecewise (fun _ => q 0 • e₁) (fun _ => q 1 • e₂)) =
            q 0 ^ s.card * q 1 ^ (n - s.card) * p n (fun k => if k ∈ s then e₁ else e₂) := by
        have heq : s.piecewise (fun _ => q 0 • e₁) (fun _ => q 1 • e₂) =
            fun k : Fin n => (if k ∈ s then q 0 else q 1) • (if k ∈ s then e₁ else e₂) := by
          ext k; by_cases hk : k ∈ s <;> simp [Finset.piecewise,hk]
        rw [heq,(p n).map_smul_univ,smul_eq_mul]
        congr 1
        rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
        have h1 : (Finset.univ.filter (fun k : Fin n => k ∈ s)).card = s.card := by
          congr 1; ext k; simp
        have h2 : (Finset.univ.filter (fun k : Fin n => ¬ k ∈ s)).card = n - s.card := by
          have := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n))) (p := fun k => k ∈ s)
          simp only [Finset.card_univ,Fintype.card_fin,h1] at this; omega
        rw [h1,h2]
      simp_rw [hpart]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1))
        (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          simpa [Fintype.card_fin] using Finset.card_le_univ s))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcard_eq : (Finset.univ.filter (fun s : Finset (Fin n) => s.card = i)) =
          (Finset.univ : Finset (Fin n)).powersetCard i := by
        ext s; simp [Finset.mem_powersetCard]
      rw [hcard_eq]
      have hsum_rw : ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
            q 0 ^ s.card * q 1 ^ (n - s.card) * p n (fun k => if k ∈ s then e₁ else e₂) =
          (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
            p n (fun k => if k ∈ s then e₁ else e₂)) * q 0 ^ i * q 1 ^ (n - i) := by
        rw [Finset.sum_mul,Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [(Finset.mem_powersetCard.mp hs).2]; ring
      rw [hsum_rw]
      have hdn : i + (n - i) = n := by omega
      have hdeq : d i (n - i) = S⁻¹ ^ n *
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
            p n (fun k => if k ∈ s then e₁ else e₂) := by
        unfold d
        generalize i + (n - i) = m at hdn ⊢
        subst hdn; rfl
      rw [hdeq]; ring
    have hval := (hasSum_group_antidiag hsm).unique (horig.congr_fun fun n => hterm_eq n)
    exact hval ▸ hsm.hasSum
  exact ⟨M,S,d,hM1,hS_pos,hd_bound,hd_sum⟩

end FirstIntegral
end Heat.Flows
