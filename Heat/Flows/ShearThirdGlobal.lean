module

public import Heat.Flows.ShearContinueGlobal
public import Heat.Flows.ShearThirdGood
public import Heat.Flows.ShearThirdFactor

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat Transnormal Quadratic TranslationODE
open scoped ContDiff
variable {A : Labels → Point} {W V : Labels → Labels}
  {a b : ℝ → ℝ} {r s : Scalar} {p x : Point} {ρ ρ' k d : ℝ} {F : ℝ → ℝ}

private lemma adapt_congr {U : Set Point} {f g : Scalar}
    (ho : IsOpen U) (he : EqOn f g U)
    (hAd : TranslationODE.Spatial.Adapted U f (TranslationODE.Spatial.logarithm f)) :
    TranslationODE.Spatial.Adapted U g (TranslationODE.Spatial.logarithm g) := by
  have heL : EqOn (TranslationODE.Spatial.logarithm f) (TranslationODE.Spatial.logarithm g) U := by
    intro y hy
    have hsp : speed f y = speed g y := by
      simp only [speed,grad_congr (he.eventuallyEq_of_mem (ho.mem_nhds hy))]
    simp only [TranslationODE.Spatial.logarithm,TranslationODE.Spatial.square,hsp]
  have hsame : TranslationODE.Same U f (TranslationODE.Spatial.logarithm f)
      g (TranslationODE.Spatial.logarithm g) := fun y hy z hz => by
    rw [he hy,he hz,heL hy,heL hz]
  have hg_ana : AnalyticOnNhd ℝ g U := fun y hy =>
    (hAd.first y hy).congr (he.eventuallyEq_of_mem (ho.mem_nhds hy))
  have hgL_ana : AnalyticOnNhd ℝ (TranslationODE.Spatial.logarithm g) U := fun y hy =>
    (hAd.second y hy).congr (heL.eventuallyEq_of_mem (ho.mem_nhds hy))
  have hreg : ∀ y ∈ U, Heat.Flows.regular g (TranslationODE.Spatial.logarithm g) y := by
    intro y hy
    have h0 := hAd.regular y hy
    unfold Heat.Flows.regular at h0 ⊢
    rwa [← grad_congr (he.eventuallyEq_of_mem (ho.mem_nhds hy)),
      ← grad_congr (heL.eventuallyEq_of_mem (ho.mem_nhds hy))]
  refine ⟨ho,hg_ana,hgL_ana,hreg,
    fun y hy => by rw [← grad_congr (he.eventuallyEq_of_mem (ho.mem_nhds hy))]; exact hAd.translation y hy,
    fun y hy => by rw [← grad_congr (heL.eventuallyEq_of_mem (ho.mem_nhds hy))]; exact hAd.fixed y hy,
    fun y hy => by
      rw [← grad_congr (he.eventuallyEq_of_mem (ho.mem_nhds hy)),← heL hy]
      exact hAd.scale y hy,
    ?_,?_,?_⟩
  · intro z hz w₁ hw₁ w₂ hw₂
    have hm := hsame.components Subset.rfl hz
    have hv := hAd.mix z hz w₁ (hm.symm.subset hw₁) w₂ (hm.symm.subset hw₂)
    have hg1 := on_arc (hm.symm.subset hw₁)
    have hg2 := on_arc (hm.symm.subset hw₂)
    dsimp only at hv ⊢
    rwa [grad_congr (he.eventuallyEq_of_mem (ho.mem_nhds hg1.1)),
      grad_congr (heL.eventuallyEq_of_mem (ho.mem_nhds hg1.1)),
      grad_congr (he.eventuallyEq_of_mem (ho.mem_nhds hg2.1)),
      grad_congr (heL.eventuallyEq_of_mem (ho.mem_nhds hg2.1))] at hv
  · intro z hz w₁ hw₁ w₂ hw₂
    have hm := hsame.components Subset.rfl hz
    have hv := hAd.drift z hz w₁ (hm.symm.subset hw₁) w₂ (hm.symm.subset hw₂)
    have hg1 := on_arc (hm.symm.subset hw₁)
    have hg2 := on_arc (hm.symm.subset hw₂)
    rwa [lap_congr (he.eventuallyEq_of_mem (ho.mem_nhds hg1.1)),
      lap_congr (he.eventuallyEq_of_mem (ho.mem_nhds hg2.1))] at hv
  · intro V hV hVo y hy
    have hrk := (hsame.restrict hV).ranks (hAd.chart.restrict hVo hV)
      (⟨hVo,fun z hz => (hg_ana z (hV hz)).contDiffAt,
        fun z hz => (hgL_ana z (hV hz)).contDiffAt,fun z hz => hreg z (hV hz)⟩) hy
    exact hrk.1.symm.trans (hAd.varies V hV hVo y hy)

lemma Directed.third_geometry (h : Directed (ball p ρ) r s A W V a b) (hr : 0 < ρ)
    (hρ' : 0 < ρ') (hsub : ball x ρ' ⊆ ball p ρ)
    (H : Clock a F (r '' ball x ρ'))
    (hAd : TranslationODE.Spatial.Adapted (ball x ρ') (F ∘ r)
      (TranslationODE.Spatial.logarithm (F ∘ r)))
    (hSame : TranslationODE.Same (ball x ρ') r s (F ∘ r)
      (TranslationODE.Spatial.logarithm (F ∘ r)))
    (hk : k ≠ 0)
    (h3 : TranslationODE.Spatial.Third (ball x ρ') (F ∘ r)
      (TranslationODE.Spatial.logarithm (F ∘ r)) k d) :
    ThirdGeometry (ball p ρ) r s := by
  obtain ⟨G,hG,hGeq,hGvel⟩ := h.global_third_label (preconnected_ball _ _) (open_ball _ _)
    (preconnected_ball _ _) hsub (mem_ball hρ') H h3.1
  let B := ball p ρ
  let U := ball x ρ'
  let ag : Scalar := G ∘ r
  let Sg : Scalar := TranslationODE.Spatial.logarithm ag
  have hag_ana : AnalyticOnNhd ℝ ag B := fun y hy =>
    (hG.analytic _ (mem_image_of_mem r hy)).comp (h.first _ hy)
  have hag_grad (y) (hy : y ∈ B) : gradient ag y = deriv G (r y) • gradient r y :=
    Heat.Weighted.grad_scalar (h.first _ hy).differentiableAt
      (hG.analytic _ (mem_image_of_mem r hy)).differentiableAt
  have hag_axis (y) (hy : y ∈ B) : gradient ag y 2 = 1 := by
    rw [hag_grad y hy,Pi.smul_apply,smul_eq_mul,h.first_velocity _ hy,
      hGvel _ (mem_image_of_mem r hy)]
  have hag_eq : EqOn (F ∘ r) ag U := fun y hy => (hGeq (mem_image_of_mem r hy)).symm
  have hAd_g : TranslationODE.Spatial.Adapted U ag Sg :=
    adapt_congr (open_ball _ _) hag_eq hAd
  have hSL_eq : EqOn (TranslationODE.Spatial.logarithm (F ∘ r)) Sg U := by
    intro y hy
    have hsp : speed (F ∘ r) y = speed ag y := by
      simp only [speed,grad_congr (hag_eq.eventuallyEq_of_mem ((open_ball _ _).mem_nhds hy))]
    simp only [Sg,TranslationODE.Spatial.logarithm,TranslationODE.Spatial.square,hsp]
  have h3_g : TranslationODE.Spatial.Third U ag Sg k d := by
    refine ⟨fun y hy => by
        rw [← lap_congr (hag_eq.eventuallyEq_of_mem ((open_ball _ _).mem_nhds hy))]
        exact h3.1 y hy,
      fun y hy => by
        rw [← lap_congr (hSL_eq.eventuallyEq_of_mem ((open_ball _ _).mem_nhds hy))]
        exact h3.2.1 y hy,
      fun y hy => by
        rw [← grad_congr (hag_eq.eventuallyEq_of_mem ((open_ball _ _).mem_nhds hy)),
          ← grad_congr (hSL_eq.eventuallyEq_of_mem ((open_ball _ _).mem_nhds hy)),← hSL_eq hy]
        exact h3.2.2 y hy⟩
  have hgood : TranslationODE.Spatial.Good B ag :=
    TranslationODE.Spatial.third_good_of_axial hag_ana hag_axis hρ' hsub hAd_g hk h3_g
  have hSg_ana : AnalyticOnNhd ℝ Sg B := fun y hy =>
    TranslationODE.Spatial.logarithm_analytic (hag_ana y hy) (hgood y hy).1
  have hSg_fix : ∀ y ∈ B, gradient Sg y 2 = 0 := fun y hy =>
    TranslationODE.Spatial.extend_real (preconnected_ball _ _) (mem_ball hρ')
      (open_ball _ _) hsub
      (fun z hz => anaCoord (anaGrad (hSg_ana z hz)) 2) (fun _ _ => analyticAt_const)
      (fun z hz => hAd_g.fixed z hz) hy
  have hlap_ag : ∀ y ∈ B, laplacian ag y = 0 := fun y hy =>
    TranslationODE.Spatial.extend_real (preconnected_ball _ _) (mem_ball hρ')
      (open_ball _ _) hsub
      (fun z hz => Fiber.anaLap (hag_ana z hz)) (fun _ _ => analyticAt_const)
      (fun z hz => h3_g.1 z hz) hy
  have hlap_Sg : ∀ y ∈ B, laplacian Sg y = 0 := fun y hy =>
    TranslationODE.Spatial.extend_real (preconnected_ball _ _) (mem_ball hρ')
      (open_ball _ _) hsub
      (fun z hz => Fiber.anaLap (hSg_ana z hz)) (fun _ _ => analyticAt_const)
      (fun z hz => h3_g.2.1 z hz) hy
  have hmix_g : ∀ y ∈ B, gradient ag y ⬝ᵥ gradient Sg y =
      exp (Sg y) ^ 2 * (k * Sg y + d) := fun y hy =>
    TranslationODE.Spatial.extend_real (preconnected_ball _ _) (mem_ball hρ')
      (open_ball _ _) hsub
      (fun z hz => anaDot (anaGrad (hag_ana z hz)) (anaGrad (hSg_ana z hz)))
      (fun z hz => ((hSg_ana z hz).rexp.pow 2).mul
        ((analyticAt_const.mul (hSg_ana z hz)).add analyticAt_const))
      (fun z hz => h3_g.2.2 z hz) hy
  have hspeed_g (y) (hy : y ∈ B) : speed ag y = 1 + exp (2 * Sg y) := by
    have hsq := TranslationODE.Spatial.logarithm_sq (hgood y hy).1
    change exp (Sg y) ^ 2 = speed ag y - 1 at hsq
    rw [show exp (2 * Sg y) = exp (Sg y) ^ 2 by rw [← Real.exp_natCast_mul]; norm_num]
    linarith
  obtain ⟨Wf,hW_ana,hW_pos,hW_mono,hW_ode⟩ := TranslationODE.third_factor (d := d) hk
  let lam : ℝ := k / (1 + exp (-2 * (-d / k)))
  let f : Scalar := fun y => Wf (Sg y) * exp (-lam * ag y)
  have hf_ana : AnalyticOnNhd ℝ f B := fun y hy =>
    ((hW_ana _ (mem_univ _)).comp (hSg_ana y hy)).mul
      ((analyticAt_const.mul (hag_ana y hy)).rexp)
  have hgrad_f (y) (hy : y ∈ B) :
      gradient f y = exp (-lam * ag y) •
        (deriv Wf (Sg y) • gradient Sg y - (lam * Wf (Sg y)) • gradient ag y) := by
    have h1 := ((hW_ana _ (mem_univ _)).comp (hSg_ana y hy)).differentiableAt
    have h2 : DifferentiableAt ℝ (fun z => exp (-lam * ag z)) y :=
      ((hag_ana y hy).differentiableAt.const_mul (-lam)).exp
    change gradient (fun z => (Wf ∘ Sg) z * (fun u => exp (-lam * u)) (ag z)) y = _
    rw [Heat.Weighted.grad_mul h1 h2,
      Heat.Weighted.grad_scalar (hSg_ana y hy).differentiableAt (hW_ana _ (mem_univ _)).differentiableAt,
      show (fun z => exp (-lam * ag z)) = (fun u => exp (-lam * u)) ∘ ag from rfl,
      Heat.Weighted.grad_scalar (hag_ana y hy).differentiableAt
        (by fun_prop : DifferentiableAt ℝ (fun u => exp (-lam * u)) (ag y))]
    have hd : deriv (fun u : ℝ => exp (-lam * u)) (ag y) = -lam * exp (-lam * ag y) := by
      rw [(((hasDerivAt_id' (ag y)).const_mul (-lam)).exp).deriv]; ring
    rw [hd]
    ext i; simp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  have hfa (y) (hy : y ∈ B) : gradient f y ⬝ᵥ gradient ag y = 0 := by
    rw [hgrad_f y hy,smul_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,
      dotProduct_comm (gradient Sg y),hmix_g y hy,
      show gradient ag y ⬝ᵥ gradient ag y = speed ag y from rfl,hspeed_g y hy]
    have hexp2 : exp (Sg y) ^ 2 = exp (2 * Sg y) := by rw [← Real.exp_natCast_mul]; norm_num
    have hexp1 : exp (2 * Sg y) * exp (-2 * Sg y) = 1 := by rw [← Real.exp_add]; norm_num
    have hode : deriv Wf (Sg y) * (k * Sg y + d) =
        lam * Wf (Sg y) * (1 + exp (-2 * Sg y)) := hW_ode (Sg y)
    rw [hexp2]
    simp only [smul_eq_mul]
    have hsub1 : exp (2 * Sg y) * (deriv Wf (Sg y) * (k * Sg y + d)) =
        exp (2 * Sg y) * (lam * Wf (Sg y) * (1 + exp (-2 * Sg y))) :=
      congrArg (exp (2 * Sg y) * ·) hode
    have hsub2 : exp (2 * Sg y) * (lam * Wf (Sg y) * (1 + exp (-2 * Sg y))) =
        lam * Wf (Sg y) * (1 + exp (2 * Sg y)) := by
      linear_combination lam * Wf (Sg y) * hexp1
    have hinner : deriv Wf (Sg y) * (exp (2 * Sg y) * (k * Sg y + d)) -
        lam * Wf (Sg y) * (1 + exp (2 * Sg y)) = 0 := by
      rw [← hsub2,← hsub1]; ring
    rw [hinner,mul_zero]
  have hf_ne : ∀ y ∈ B, gradient f y ≠ 0 := by
    intro y hy hz
    rw [hgrad_f y hy] at hz
    have h0 := (smul_eq_zero.mp hz).resolve_left (exp_pos _).ne'
    have h2 := congrFun h0 2
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,hSg_fix y hy,
      hag_axis y hy,mul_zero,mul_one,zero_sub,neg_eq_zero] at h2
    rw [h2,zero_smul,sub_zero] at h0
    exact (hgood y hy).2 ((smul_eq_zero.mp h0).resolve_left (hW_pos _).ne')
  have hsa (y) (hy : y ∈ B) : gradient s y ⬝ᵥ gradient ag y = 0 := by
    rw [hag_grad y hy,dotProduct_smul,smul_eq_mul,dotProduct_comm,h.perpendicular _ hy,mul_zero]
  have hcross_U : ∀ y ∈ U, gradient s y ⨯₃ gradient f y = 0 := by
    intro y hy
    have hyB : y ∈ B := hsub hy
    have hSm_g : TranslationODE.Same U r s ag Sg := fun z hz w hw => by
      rw [hSame z hz w hw,hag_eq hz,hag_eq hw,hSL_eq hz,hSL_eq hw]
    have hbas : basicOnArcs ag Sg U s := fun z hz w₁ hw₁ w₂ hw₂ =>
      (pair_eq_iff.mp ((hSm_g.pair (on_arc hw₁).1 (on_arc hw₂).1).mpr
        (pair_eq_iff.mpr ⟨(on_arc hw₁).2.1.trans (on_arc hw₂).2.1.symm,
          (on_arc hw₁).2.2.trans (on_arc hw₂).2.2.symm⟩))).2
    obtain ⟨c₁,c₂,hc_eq⟩ := hAd_g.chart.gradient_arc
      (fun z hz => (h.second _ (hsub hz)).contDiffAt) hbas hy
    have hgr := hc_eq y (mem_arc _ _ hy)
    have horth := hsa y hyB
    rw [hgr,add_dotProduct,smul_dotProduct,smul_dotProduct,
      show gradient ag y ⬝ᵥ gradient ag y = speed ag y from rfl,hspeed_g y hyB,
      dotProduct_comm (gradient Sg y),hmix_g y hyB] at horth
    have hexp2 : exp (Sg y) ^ 2 = exp (2 * Sg y) := by rw [← Real.exp_natCast_mul]; norm_num
    have hexp1 : exp (2 * Sg y) * exp (-2 * Sg y) = 1 := by rw [← Real.exp_add]; norm_num
    have hode : deriv Wf (Sg y) * (k * Sg y + d) =
        lam * Wf (Sg y) * (1 + exp (-2 * Sg y)) := hW_ode (Sg y)
    rw [hexp2] at horth
    simp only [smul_eq_mul] at horth
    have hmul : (c₁ * deriv Wf (Sg y) + c₂ * lam * Wf (Sg y)) * (1 + exp (2 * Sg y)) = 0 := by
      have hsub1 : exp (2 * Sg y) * (deriv Wf (Sg y) * (k * Sg y + d)) =
          exp (2 * Sg y) * (lam * Wf (Sg y) * (1 + exp (-2 * Sg y))) :=
        congrArg (exp (2 * Sg y) * ·) hode
      have hsub2 : exp (2 * Sg y) * (lam * Wf (Sg y) * (1 + exp (-2 * Sg y))) =
          lam * Wf (Sg y) * (1 + exp (2 * Sg y)) := by
        linear_combination lam * Wf (Sg y) * hexp1
      have hsub3 : c₁ * deriv Wf (Sg y) * (1 + exp (2 * Sg y)) +
          c₂ * (exp (2 * Sg y) * (deriv Wf (Sg y) * (k * Sg y + d))) = 0 := by
        linear_combination deriv Wf (Sg y) * horth
      rw [hsub1,hsub2] at hsub3
      linarith
    have hcoef : c₁ * deriv Wf (Sg y) = -c₂ * lam * Wf (Sg y) := by
      linarith [(mul_eq_zero.mp hmul).resolve_right (by positivity)]
    have hpar : gradient s y = (c₂ / (exp (-lam * ag y) * deriv Wf (Sg y))) • gradient f y := by
      rw [hgr,hgrad_f y hyB]
      have hne1 : exp (-lam * ag y) ≠ 0 := (exp_pos _).ne'
      have hne2 : deriv Wf (Sg y) ≠ 0 := (hW_pos _).ne'
      ext i
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      field_simp
      linear_combination hcoef * gradient ag y i
    rw [hpar,map_smul,LinearMap.smul_apply,cross_self,smul_zero]
  have hcross_B : ∀ y ∈ B, ∀ i : Fin 3, (gradient s y ⨯₃ gradient f y) i = 0 := by
    intro y hy i
    refine TranslationODE.Spatial.extend_real (preconnected_ball _ _) (mem_ball hρ')
      (open_ball _ _) hsub
      (fun z hz => anaCoord (anaCross (anaGrad (h.second _ hz)) (anaGrad (hf_ana z hz))) i)
      (fun _ _ => analyticAt_const)
      (fun z hz => by simpa using congrFun (hcross_U z hz) i) hy
  obtain ⟨Ψ,hΨ⟩ := TranslationODE.Spatial.analytic_change (open_ball _ _) (preconnected_ball _ _)
    h.second (fun _ hy => h.second_ne hy) hf_ana hf_ne (fun y hy =>
      parallel (funext (hcross_B y hy)) (h.second_ne hy))
  have hSame_B : TranslationODE.Same B r s ag Sg := by
    intro y hy z hz
    constructor
    · rintro ⟨hr_eq,hs_eq⟩
      have hag' : ag y = ag z := congrArg G hr_eq
      have hf' : f y = f z := by
        rw [hΨ.identity hy,hΨ.identity hz,Function.comp_apply,Function.comp_apply,hs_eq]
      simp only [f,hag'] at hf'
      exact ⟨hag',hW_mono.injective (mul_right_cancel₀ (exp_pos _).ne' hf')⟩
    rintro ⟨hag',hSg'⟩
    have hr_eq : r y = r z :=
      hG.inj (mem_image_of_mem r hy) (mem_image_of_mem r hz) hag'
    have hf' : f y = f z := by simp only [f,hag',hSg']
    rw [hΨ.identity hy,hΨ.identity hz,Function.comp_apply,Function.comp_apply] at hf'
    exact ⟨hr_eq,hΨ.injective (mem_image_of_mem s hy) (mem_image_of_mem s hz) hf'⟩
  have hreg_B : ∀ y ∈ B, Heat.Flows.regular ag Sg y := by
    intro y hy hz
    have h0 : gradient ag y 1 * gradient Sg y 2 - gradient ag y 2 * gradient Sg y 1 = 0 :=
      congrFun hz 0
    have h1 : gradient ag y 2 * gradient Sg y 0 - gradient ag y 0 * gradient Sg y 2 = 0 :=
      congrFun hz 1
    rw [hSg_fix y hy,hag_axis y hy] at h0 h1
    apply (hgood y hy).2
    funext i; fin_cases i
    · change gradient Sg y 0 = 0; linarith
    · change gradient Sg y 1 = 0; linarith
    · exact hSg_fix y hy
  have hAd_B : TranslationODE.Spatial.Adapted B ag Sg := by
    refine ⟨open_ball _ _,hag_ana,hSg_ana,hreg_B,hag_axis,hSg_fix,
      fun y hy => by
        have hsq := TranslationODE.Spatial.logarithm_sq (hgood y hy).1
        change exp (Sg y) ^ 2 = speed ag y - 1 at hsq
        rw [speed] at hsq; linarith,
      fun z hz w₁ hw₁ w₂ hw₂ => by
        dsimp only
        rw [hmix_g _ (on_arc hw₁).1,hmix_g _ (on_arc hw₂).1,
          (on_arc hw₁).2.2.trans (on_arc hw₂).2.2.symm],
      fun z hz w₁ hw₁ w₂ hw₂ => by
        rw [hlap_ag _ (on_arc hw₁).1,hlap_ag _ (on_arc hw₂).1],
      fun V hV hVo y hy => by
        have hch_g : Snapshot.Chart V ag Sg :=
          ⟨hVo,fun z hz => (hag_ana z (hV hz)).contDiffAt,
            fun z hz => (hSg_ana z (hV hz)).contDiffAt,fun z hz => hreg_B z (hV hz)⟩
        have hrk := (hSame_B.restrict hV).ranks ((Vertical.chart h.toLineChart).restrict hVo hV)
          hch_g hy
        exact hrk.1.symm.trans (h.varies V hV hVo y hy)⟩
  have h3_B : TranslationODE.Spatial.Third B ag Sg k d := ⟨hlap_ag,hlap_Sg,hmix_g⟩
  obtain ⟨R,k',l',C,F',ζ,hF',hs'⟩ := (Disk.third hAd_B hr hk h3_B).geometry
  exact ⟨R,k',l',C,F',ζ,hF',(hSame_B.pull (R := R) rfl).trans hs'⟩

end Spatial
end Moving
end Heat.Flows
