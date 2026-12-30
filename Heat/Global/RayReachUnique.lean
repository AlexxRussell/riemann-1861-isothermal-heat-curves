module

public import Heat.Global.RayReachGlobal

@[expose] public section

/-! Global unique determination of classical heat solutions from a local germ
(`prop:reach(2)` final sentence, cited by `thm:chain-tree(1)` and
`cor:marked-prop(c)`). -/

noncomputable section
namespace Heat.Global.RayReach
open Real Filter Set Heat.Flows Heat.Flows.RayReach Heat.Flows.Thermal
open scoped Topology

private lemma convex_openBallR (R : ℝ) : Convex ℝ (openBallR R) := by
  intro x hx y hy a b ha hb hab
  change euclNorm (a • x + b • y) < R
  have htri : euclNorm (a • x + b • y) ≤ a * euclNorm x + b * euclNorm y := by
    have hnonneg : 0 ≤ a * euclNorm x + b * euclNorm y :=
      add_nonneg (mul_nonneg ha (euclNorm_nonneg x)) (mul_nonneg hb (euclNorm_nonneg y))
    rw [← sq_le_sq₀ (euclNorm_nonneg _) hnonneg, euclNorm_sq, add_sq,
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
        (abs_of_nonneg (mul_nonneg (euclNorm_nonneg x) (euclNorm_nonneg y))))
    have heq : normSq (a • x + b • y) =
        a ^ 2 * normSq x + 2 * a * b * (x ⬝ᵥ y) + b ^ 2 * normSq y := by
      simp only [normSq, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [heq]
    nlinarith [mul_nonneg ha hb]
  have h1 : a * euclNorm x + b * euclNorm y < a * R + b * R := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0 hb1; simp only [zero_mul, one_mul, zero_add]; exact hy
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [mul_lt_mul_of_pos_left hx hap, mul_le_mul_of_nonneg_left hy.le hb]
  linarith [show a * R + b * R = R by rw [← add_mul, hab, one_mul]]

/-- Two holomorphic functions on `domainC R` that agree on a real neighborhood
of one point `ξ ∈ B_R(0)` agree on all of `B_R(0)` (and on `domainC R`). -/
theorem global_ext_unique {R : ℝ} {f g : (Fin 3 → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (domainC R)) (hg : DifferentiableOn ℂ g (domainC R))
    {ξ : Point} (hξ : ξ ∈ openBallR R)
    (hvan : ∀ᶠ y in 𝓝 ξ, f (toC y) = g (toC y)) :
    ∀ x ∈ openBallR R, f (toC x) = g (toC x) := by
  intro x hx
  let line : ℂ → (Fin 3 → ℂ) := fun ζ => toC ξ + ζ • (toC x - toC ξ)
  let S : Set ℂ := line ⁻¹' domainC R
  have hline_cont : Continuous line := by
    change Continuous fun ζ : ℂ => toC ξ + ζ • (toC x - toC ξ)
    fun_prop
  have hS_open : IsOpen S := (isOpen_domainC R).preimage hline_cont
  have hIcc : Set.Icc (0 : ℝ) 1 ⊆ (fun s : ℝ => (s : ℂ)) ⁻¹' S := by
    intro s hs
    have hpt : line (s : ℂ) = toC ((1 - s) • ξ + s • x) := by
      funext i
      simp only [line, toC, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast; ring
    change line (s : ℂ) ∈ domainC R
    rw [hpt]
    exact toC_mem_domainC (convex_openBallR R hξ hx (sub_nonneg.mpr hs.2) hs.1 (by ring))
  have h0S : (0 : ℂ) ∈ S := hIcc ⟨le_rfl, zero_le_one⟩
  have h1S : (1 : ℂ) ∈ S := hIcc ⟨zero_le_one, le_rfl⟩
  let C : Set ℂ := connectedComponentIn S 0
  have hC_open : IsOpen C := hS_open.connectedComponentIn
  have hC_sub : C ⊆ S := connectedComponentIn_subset S 0
  have h0C : (0 : ℂ) ∈ C := mem_connectedComponentIn h0S
  have h1C : (1 : ℂ) ∈ C := by
    have hseg : (fun s : ℝ => (s : ℂ)) '' Set.Icc (0 : ℝ) 1 ⊆ S := by
      rintro _ ⟨s, hs, rfl⟩; exact hIcc hs
    have hpre : IsPreconnected ((fun s : ℝ => (s : ℂ)) '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
    exact hpre.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ hseg
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hline_diff : Differentiable ℂ line := fun ζ =>
    differentiableAt_pi.mpr fun i => by
      change DifferentiableAt ℂ (fun w : ℂ => (ξ i : ℂ) + w * ((x i : ℂ) - (ξ i : ℂ))) ζ
      exact (differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))
  let φ : ℂ → ℂ := fun ζ => f (line ζ) - g (line ζ)
  have hφ_ana : AnalyticOnNhd ℂ φ C :=
    (((hf.sub hg).comp hline_diff.differentiableOn (fun _ hζ => hC_sub hζ))).analyticOnNhd hC_open
  have hreal_zero : ∀ᶠ s : ℝ in 𝓝 0, φ (s : ℂ) = 0 := by
    have hcont_s : Continuous (fun s : ℝ => ξ + s • (x - ξ)) := by fun_prop
    have ht : Tendsto (fun s : ℝ => ξ + s • (x - ξ)) (𝓝 0) (𝓝 ξ) := by
      simpa using hcont_s.tendsto 0
    filter_upwards [ht.eventually hvan] with s hs
    have hpt : line (s : ℂ) = toC (ξ + s • (x - ξ)) := by
      funext i
      simp only [line, toC, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast; ring
    change f (line (s : ℂ)) - g (line (s : ℂ)) = 0
    rw [hpt, hs, sub_self]
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), φ ζ = 0 := by
    have ht_inv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_seq : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := (Complex.continuous_ofReal.tendsto 0).comp ht_inv
        simpa only [Complex.ofReal_zero, Function.comp_def] using h
      · exact Eventually.of_forall fun n => by
          change ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ 0
          exact_mod_cast (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))
    exact (Filter.frequently_map.mpr ((ht_inv.eventually hreal_zero).frequently)).filter_mono ht_seq
  have hev : φ =ᶠ[𝓝 (0 : ℂ)] 0 :=
    (hφ_ana 0 h0C).frequently_zero_iff_eventually_zero.mp hfreq
  have heq := hφ_ana.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
    isPreconnected_connectedComponentIn h0C hev h1C
  exact sub_eq_zero.mp (by simpa [φ, line] using heq)

/-- Global uniqueness from a local spatial germ at a single point `ξ ∈ B_R(0)`
(`prop:reach(2)` final sentence). -/
theorem global_heat_unique_from_germ {R : ℝ} {I : Set ℝ} {u₁ u₂ : ℝ → Scalar}
    (h₁ : ClassicalOn (openBallR R) I u₁) (h₂ : ClassicalOn (openBallR R) I u₂)
    (hi : IsOpen I) {t : ℝ} (ht : t ∈ I) {ξ : Point} (hξ : ξ ∈ openBallR R)
    (hgerm : ∀ᶠ y in 𝓝 ξ, u₁ t y = u₂ t y) :
    ∀ x ∈ openBallR R, u₁ t x = u₂ t x := by
  obtain ⟨f, hf_diff, hf_real⟩ := global_holomorphic_extension h₁ hi ht
  obtain ⟨g, hg_diff, hg_real⟩ := global_holomorphic_extension h₂ hi ht
  have hvan : ∀ᶠ y in 𝓝 ξ, f (toC y) = g (toC y) := by
    filter_upwards [(isOpen_openBallR R).mem_nhds hξ, hgerm] with y hy heq
    rw [hf_real y hy, hg_real y hy, heq]
  intro x hx
  have hfg := global_ext_unique hf_diff hg_diff hξ hvan x hx
  rw [hf_real x hx, hg_real x hx] at hfg
  exact_mod_cast hfg

/-- Global spacetime uniqueness on `B_R(0) × I` from matching germs at `ξ ∈ B_R(0)`. -/
theorem global_heat_unique_spacetime {R : ℝ} {I : Set ℝ} {u₁ u₂ : ℝ → Scalar}
    (h₁ : ClassicalOn (openBallR R) I u₁) (h₂ : ClassicalOn (openBallR R) I u₂)
    (hi : IsOpen I) {ξ : Point} (hξ : ξ ∈ openBallR R)
    (hgerm : ∀ t ∈ I, ∀ᶠ y in 𝓝 ξ, u₁ t y = u₂ t y) :
    ∀ t ∈ I, ∀ x ∈ openBallR R, u₁ t x = u₂ t x :=
  fun _ ht => global_heat_unique_from_germ h₁ h₂ hi ht hξ (hgerm _ ht)

end Heat.Global.RayReach
