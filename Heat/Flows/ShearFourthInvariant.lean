module

public import Heat.Flows.ShearFourthBranch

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
open Transnormal.Translation
open scoped ContDiff
variable {A : Labels → Point} {W V : Labels → Labels}
  {a b : ℝ → ℝ} {r s : Scalar} {p x : Point} {ρ ρ' k : ℝ} {F : ℝ → ℝ}

private lemma slice_injective (k q₀ : ℝ) :
    Function.Injective (fun u : ℝ => u + (k ^ 2 / 2) * q₀ ^ 2 * exp (2 * u)) := by
  refine (strictMono_of_deriv_pos fun u => ?_).injective
  have hd : HasDerivAt (fun v : ℝ => v + (k ^ 2 / 2) * q₀ ^ 2 * exp (2 * v))
      (1 + (k ^ 2 / 2) * q₀ ^ 2 * (exp (2 * u) * (2 * 1))) u :=
    (hasDerivAt_id' u).add ((((hasDerivAt_id' u).const_mul 2).exp).const_mul _)
  rw [hd.deriv]
  have hpos : 0 ≤ k ^ 2 / 2 * q₀ ^ 2 * (exp (2 * u) * (2 * 1)) := by positivity
  linarith

lemma Directed.fourth_geometry (h : Directed (ball p ρ) r s A W V a b)
    (hρ' : 0 < ρ') (hsub : ball x ρ' ⊆ ball p ρ)
    (H : Clock a F (r '' ball x ρ'))
    (hAd : TranslationODE.Spatial.Adapted (ball x ρ') (F ∘ r)
      (TranslationODE.Spatial.logarithm (F ∘ r)))
    (hSame : TranslationODE.Same (ball x ρ') r s (F ∘ r)
      (TranslationODE.Spatial.logarithm (F ∘ r)))
    (hk : k ≠ 0)
    (h4 : TranslationODE.Spatial.Fourth (ball x ρ') (F ∘ r)
      (TranslationODE.Spatial.logarithm (F ∘ r)) k) :
    FourthGeometry (ball p ρ) r s := by
  have h4lap : ∀ y ∈ ball x ρ', laplacian (F ∘ r) y = k * (speed (F ∘ r) y - 1) := by
    intro y hy
    rw [h4.1 y hy,← hAd.square_eq hy]
    rfl
  obtain ⟨R,l,d₀,θ,hl,hθ,hZ,hθeq,hrad⟩ := Disk.polar hAd hρ' hk h4
  obtain ⟨G,hG,hGeq,hGode⟩ := h.global_fourth_label (preconnected_ball _ _) (open_ball _ _)
    (preconnected_ball _ _) hsub (mem_ball hρ') H hk hl h4lap
  let B' := ball (R.rev.act p) ρ
  let U' := ball (R.rev.act x) ρ'
  let r' : Scalar := r ∘ R.act
  let s' : Scalar := s ∘ R.act
  let q : Scalar := G ∘ r'
  let Θ : Scalar := fun y => q y * exp (k * Heat.Weighted.Z y)
  have hB' : R.act ⁻¹' ball p ρ = B' := R.pull_ball p ρ
  have hU' : R.act ⁻¹' ball x ρ' = U' := R.pull_ball x ρ'
  have hU'sub : U' ⊆ B' := by
    intro y hy; rw [← hB']; exact hsub (hU'.symm.subset hy)
  have hr'_ana : AnalyticOnNhd ℝ r' B' := fun y hy =>
    (h.first _ (hB'.symm.subset hy)).comp (R.analytic y)
  have hs'_ana : AnalyticOnNhd ℝ s' B' := fun y hy =>
    (h.second _ (hB'.symm.subset hy)).comp (R.analytic y)
  have hq_ana : AnalyticOnNhd ℝ q B' := fun y hy =>
    AnalyticAt.comp (g := G) (f := r')
      (hG.analytic (r' y) (mem_image_of_mem r (hB'.symm.subset hy))) (hr'_ana y hy)
  have hZ_ana : ∀ y : Point, AnalyticAt ℝ Heat.Weighted.Z y := fun y =>
    (show ContDiffAt ℝ ω Heat.Weighted.Z y by unfold Heat.Weighted.Z; fun_prop).analyticAt
  have hΘ_ana : AnalyticOnNhd ℝ Θ B' := fun y hy =>
    (hq_ana y hy).mul ((analyticAt_const.mul (hZ_ana y)).rexp)
  have hΘ_eq : EqOn Θ θ U' := by
    intro y hy
    have hyU : R.act y ∈ ball x ρ' := hU'.symm.subset hy
    change G (r (R.act y)) * exp (k * Heat.Weighted.Z y) = θ y
    rw [hGeq (mem_image_of_mem r hyU),hθeq y,Disk.angleWeight,Function.comp_apply,
      Disk.horizontal_eq,Helix.weight,hZ y,mul_assoc,← Real.exp_add]
    simp only [Function.comp_apply]; congr 2; ring
  have hΘ_branch : Polar.Branch B' Θ :=
    branch_of_relation (open_ball _ _) (preconnected_ball _ _) (open_ball _ _)
      (mem_ball hρ') hU'sub Θ θ hΘ_ana hΘ_eq hθ
  have hq_scaled : q = Helix.scaled k Θ := by
    funext y
    simp only [Helix.scaled,Helix.weight,Θ,mul_assoc,← Real.exp_add]
    have : k * Heat.Weighted.Z y + -k * Heat.Weighted.Z y = 0 := by ring
    rw [this,Real.exp_zero,mul_one]
  let P : Scalar := Helix.level k
  let t : Scalar := fun y => P y + (k ^ 2 / 2) * q y ^ 2 * exp (2 * P y)
  have hP_ana : AnalyticOnNhd ℝ P B' := fun y hy =>
    (((Polar.radial_analytic (hΘ_branch.away y hy)).contDiffAt (n := ω)).log
      (hΘ_branch.away y hy).ne').analyticAt.add
      (analyticAt_const.mul (hZ_ana y))
  have ht_ana : AnalyticOnNhd ℝ t B' := fun y hy =>
    (hP_ana y hy).add ((analyticAt_const.mul ((hq_ana y hy).pow 2)).mul
      ((analyticAt_const.mul (hP_ana y hy)).rexp))
  have hgrad_P (y) (hy : y ∈ B') :
      gradient P y = (Heat.Weighted.r y)⁻¹ • gradient Heat.Weighted.r y +
        k • gradient Heat.Weighted.Z y := by
    have hr_pos := hΘ_branch.away y hy
    have h₁ : DifferentiableAt ℝ (log ∘ Heat.Weighted.r) y :=
      (Polar.radial_analytic hr_pos).differentiableAt.log hr_pos.ne'
    have h₂ : DifferentiableAt ℝ (Helix.axial k ∘ Heat.Weighted.Z) y :=
      ((Heat.Weighted.smooth_Z y).differentiableAt (by decide)).const_mul k
    change gradient (fun z => (log ∘ Heat.Weighted.r) z + (Helix.axial k ∘ Heat.Weighted.Z) z) y = _
    rw [Heat.Weighted.grad_add h₁ h₂,Helix.log_grad hr_pos,Helix.axial_grad]
  have hgrad_q (y) (hy : y ∈ B') :
      gradient q y = Helix.weight k (Heat.Weighted.Z y) • gradient Θ y +
        (-k * q y) • gradient Heat.Weighted.Z y := by
    rw [hq_scaled]
    have h₂ : DifferentiableAt ℝ (Helix.weight k ∘ Heat.Weighted.Z) y :=
      (((Heat.Weighted.smooth_Z y).differentiableAt (by decide)).const_mul (-k)).exp
    change gradient (fun z => Θ z * (Helix.weight k ∘ Heat.Weighted.Z) z) y = _
    rw [Heat.Weighted.grad_mul (hΘ_ana y hy).differentiableAt h₂,
      Helix.weight_grad]
    simp only [Helix.scaled,Function.comp_apply,smul_smul]
    congr 1; ring_nf
  have hPq (y) (hy : y ∈ B') : gradient P y ⬝ᵥ gradient q y = -k ^ 2 * q y := by
    have hr_pos := hΘ_branch.away y hy
    rw [hgrad_P y hy,hgrad_q y hy,add_dotProduct,dotProduct_add,dotProduct_add,
      smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
      smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
      hΘ_branch.perpendicular hy,Helix.radial_Z hr_pos,
      dotProduct_comm (gradient Heat.Weighted.Z y) (gradient Θ y),
      show gradient Θ y ⬝ᵥ gradient Heat.Weighted.Z y = 0 by
        simp [hΘ_branch.grad hy,Heat.Weighted.z_grad],
      Helix.unit_Z]
    ring
  have hqq (y) (hy : y ∈ B') :
      gradient q y ⬝ᵥ gradient q y = exp (-2 * P y) + k ^ 2 * q y ^ 2 := by
    have hr_pos := hΘ_branch.away y hy
    rw [hgrad_q y hy,add_dotProduct,dotProduct_add,dotProduct_add,
      smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
      smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
      hΘ_branch.norm hy,Helix.unit_Z,
      show gradient Θ y ⬝ᵥ gradient Heat.Weighted.Z y = 0 by
        simp [hΘ_branch.grad hy,Heat.Weighted.z_grad],
      dotProduct_comm (gradient Heat.Weighted.Z y) (gradient Θ y),
      show gradient Θ y ⬝ᵥ gradient Heat.Weighted.Z y = 0 by
        simp [hΘ_branch.grad hy,Heat.Weighted.z_grad]]
    have hexp : exp (-2 * P y) = (Helix.weight k (Heat.Weighted.Z y) / Heat.Weighted.r y) ^ 2 := by
      simp only [P,Helix.level,Helix.axial,Helix.weight]
      rw [div_pow,← Real.exp_natCast_mul,show -2 * (log (Heat.Weighted.r y) + k * Heat.Weighted.Z y) =
        -(2 * log (Heat.Weighted.r y)) + 2 * (-k * Heat.Weighted.Z y) by ring,
        Real.exp_add,Real.exp_neg,show (2 : ℝ) * log (Heat.Weighted.r y) =
          ((2 : ℕ) : ℝ) * log (Heat.Weighted.r y) by norm_num,
        Real.exp_natCast_mul,Real.exp_log hr_pos,div_eq_mul_inv,mul_comm]
      norm_num
    rw [hexp]
    have hrne : Heat.Weighted.r y ≠ 0 := hr_pos.ne'
    have h1 : Heat.Weighted.r y ^ 2 * (Heat.Weighted.r y)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow,mul_inv_cancel₀ hrne,one_pow]
    field_simp
    linear_combination Helix.weight k (Heat.Weighted.Z y) ^ 2 * h1
  have hgrad_t (y) (hy : y ∈ B') :
      gradient t y = (1 + k ^ 2 * q y ^ 2 * exp (2 * P y)) • gradient P y +
        (k ^ 2 * q y * exp (2 * P y)) • gradient q y := by
    have hq_d := (hq_ana y hy).differentiableAt
    have hP_d := (hP_ana y hy).differentiableAt
    have hg1 : gradient (fun z => (k ^ 2 / 2) * q z ^ 2) y =
        (k ^ 2 * q y) • gradient q y := by
      rw [show (fun z => (k ^ 2 / 2) * q z ^ 2) = (fun u => (k ^ 2 / 2) * u ^ 2) ∘ q from rfl,
        Heat.Weighted.grad_scalar hq_d (by fun_prop : DifferentiableAt ℝ (fun u => (k^2/2)*u^2) (q y))]
      have : deriv (fun u : ℝ => (k ^ 2 / 2) * u ^ 2) (q y) = k ^ 2 * q y := by
        rw [(((hasDerivAt_pow 2 (q y)).const_mul (k ^ 2 / 2))).deriv]; ring
      rw [this]
    have hg2 : gradient (fun z => exp (2 * P z)) y =
        (2 * exp (2 * P y)) • gradient P y := by
      rw [show (fun z => exp (2 * P z)) = (fun u => exp (2 * u)) ∘ P from rfl,
        Heat.Weighted.grad_scalar hP_d (by fun_prop : DifferentiableAt ℝ (fun u => exp (2 * u)) (P y))]
      have : deriv (fun u : ℝ => exp (2 * u)) (P y) = 2 * exp (2 * P y) := by
        rw [(((hasDerivAt_id' (P y)).const_mul 2).exp).deriv]; ring
      rw [this]
    let g1 : Scalar := fun z => (k ^ 2 / 2) * q z ^ 2
    let g2 : Scalar := fun z => exp (2 * P z)
    let g12 : Scalar := fun z => g1 z * g2 z
    have hg1d : DifferentiableAt ℝ g1 y := (hq_d.pow 2).const_mul _
    have hg2d : DifferentiableAt ℝ g2 y := (hP_d.const_mul 2).exp
    have hmul_g : gradient g12 y = g2 y • gradient g1 y + g1 y • gradient g2 y :=
      Heat.Weighted.grad_mul hg1d hg2d
    have hadd : gradient (fun z => P z + g12 z) y = gradient P y + gradient g12 y :=
      Heat.Weighted.grad_add hP_d (hg1d.mul hg2d)
    change gradient (fun z => P z + g12 z) y = _
    rw [hadd,hmul_g,hg1,hg2,smul_smul,smul_smul]
    ext i; simp only [g1,g2,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  have htq (y) (hy : y ∈ B') : gradient t y ⬝ᵥ gradient q y = 0 := by
    rw [hgrad_t y hy,add_dotProduct,smul_dotProduct,smul_dotProduct,hPq y hy,hqq y hy]
    have hexp : exp (2 * P y) * exp (-2 * P y) = 1 := by
      rw [← Real.exp_add]; norm_num
    simp only [smul_eq_mul]
    linear_combination k ^ 2 * q y * hexp
  have ht_ne : ∀ y ∈ B', gradient t y ≠ 0 := by
    intro y hy hz
    have hr_pos := hΘ_branch.away y hy
    have hd : gradient t y ⬝ᵥ gradient Heat.Weighted.r y = 0 := by rw [hz,zero_dotProduct]
    rw [hgrad_t y hy,add_dotProduct,smul_dotProduct,smul_dotProduct,
      hgrad_P y hy,add_dotProduct,smul_dotProduct,smul_dotProduct,
      Polar.radius_unit hr_pos,dotProduct_comm (gradient Heat.Weighted.Z y),
      Helix.radial_Z hr_pos,
      hgrad_q y hy,add_dotProduct,smul_dotProduct,smul_dotProduct,
      dotProduct_comm (gradient Θ y),hΘ_branch.perpendicular hy,
      dotProduct_comm (gradient Heat.Weighted.Z y),Helix.radial_Z hr_pos] at hd
    simp only [smul_eq_mul,mul_zero,add_zero,mul_one] at hd
    have hpos : 0 < (1 + k ^ 2 * q y ^ 2 * exp (2 * P y)) * (Heat.Weighted.r y)⁻¹ := by positivity
    exact hpos.ne' hd
  have hqr_grad (y) (hy : y ∈ B') : gradient q y = deriv G (r' y) • gradient r' y :=
    Heat.Weighted.grad_scalar (hr'_ana y hy).differentiableAt
      (hG.analytic _ (mem_image_of_mem r (hB'.symm.subset hy))).differentiableAt
  have hs'q (y) (hy : y ∈ B') : gradient s' y ⬝ᵥ gradient q y = 0 := by
    have hyB : R.act y ∈ ball p ρ := hB'.symm.subset hy
    rw [hqr_grad y hy,dotProduct_smul,smul_eq_mul,
      R.grad_at (h.second _ hyB).differentiableAt,
      R.grad_at (h.first _ hyB).differentiableAt,R.scalar,
      dotProduct_comm,h.perpendicular _ hyB,mul_zero]
  have hs'_ne : ∀ y ∈ B', gradient s' y ≠ 0 := by
    intro y hy hz
    have hyB : R.act y ∈ ball p ρ := hB'.symm.subset hy
    rw [R.grad_at (h.second _ hyB).differentiableAt] at hz
    apply h.second_ne hyB
    have := congrArg (R.O *ᵥ ·) hz
    rw [mulVec_mulVec,R.orth,one_mulVec,mulVec_zero] at this
    exact this
  have hcross_U : ∀ y ∈ U', gradient s' y ⨯₃ gradient t y = 0 := by
    intro y hy
    have hyB : y ∈ B' := hU'sub hy
    have hyU : R.act y ∈ ball x ρ' := hU'.symm.subset hy
    have hSm' : TranslationODE.Same U' r' s' (F ∘ r')
        (TranslationODE.Spatial.logarithm (F ∘ r) ∘ R.act) := hSame.pull hU'
    have hbas : basicOnArcs (F ∘ r') (TranslationODE.Spatial.logarithm (F ∘ r) ∘ R.act) U' s' := by
      intro z hz w₁ hw₁ w₂ hw₂
      exact (pair_eq_iff.mp ((hSm'.pair (on_arc hw₁).1 (on_arc hw₂).1).mpr
        (pair_eq_iff.mpr ⟨(on_arc hw₁).2.1.trans (on_arc hw₂).2.1.symm,
          (on_arc hw₁).2.2.trans (on_arc hw₂).2.2.symm⟩))).2
    obtain ⟨c₁,c₂,hc_eq⟩ := (R.chart hAd.chart).gradient_arc
      (fun z hz => (hs'_ana z (hU'sub (hU'.subset hz))).contDiffAt)
      (by simpa only [hU',r',Function.comp_def] using hbas)
      (hU'.symm.subset hy)
    have hgr_eq := hc_eq y (by simpa only [hU'] using mem_arc _ _ hy)
    have hq_loc : q =ᶠ[𝓝 y] fun z => l * exp (-k * (F ∘ r') z) := by
      filter_upwards [(open_ball _ _).mem_nhds hy] with z hz
      exact hGeq (mem_image_of_mem r (hU'.symm.subset hz))
    have hP_loc : P =ᶠ[𝓝 y] fun z =>
        k * (F ∘ r') z - (TranslationODE.Spatial.logarithm (F ∘ r) ∘ R.act) z - d₀ := by
      filter_upwards [(open_ball _ _).mem_nhds hy] with z hz
      have h1 := hrad z hz
      rw [Disk.radius_eq,hZ z] at h1
      simp only [P,Helix.level,Helix.axial,Function.comp_apply,r'] at h1 ⊢
      linarith
    have hFq : gradient q y = (-k * q y) • gradient (F ∘ r') y := by
      have hFd : DifferentiableAt ℝ (F ∘ r') y :=
        (AnalyticAt.comp (g := F) (f := r')
          (H.analytic (r' y) (mem_image_of_mem r hyU)) (hr'_ana y hyB)).differentiableAt
      rw [grad_congr hq_loc,
        show (fun z => l * exp (-k * (F ∘ r') z)) = (fun u => l * exp (-k * u)) ∘ (F ∘ r') from rfl,
        Heat.Weighted.grad_scalar hFd
        (by fun_prop : DifferentiableAt ℝ (fun u => l * exp (-k * u)) ((F ∘ r') y))]
      have hd : deriv (fun u : ℝ => l * exp (-k * u)) ((F ∘ r') y) = -k * q y := by
        rw [((((hasDerivAt_id' ((F ∘ r') y)).const_mul (-k)).exp).const_mul l).deriv]
        have := hGeq (mem_image_of_mem r hyU)
        change G (r' y) = l * exp (-k * F (r' y)) at this
        rw [show q y = G (r' y) from rfl,this]; simp only [Function.comp_apply]; ring
      rw [hd]
    have hFP : gradient P y =
        k • gradient (F ∘ r') y - gradient (TranslationODE.Spatial.logarithm (F ∘ r) ∘ R.act) y := by
      have hFd : DifferentiableAt ℝ (F ∘ r') y :=
        (AnalyticAt.comp (g := F) (f := r')
          (H.analytic (r' y) (mem_image_of_mem r hyU)) (hr'_ana y hyB)).differentiableAt
      have hbd : DifferentiableAt ℝ (TranslationODE.Spatial.logarithm (F ∘ r) ∘ R.act) y :=
        ((hAd.second _ hyU).comp (R.analytic y)).differentiableAt
      rw [grad_congr hP_loc,
        show (fun z => k * (F ∘ r') z - (TranslationODE.Spatial.logarithm (F ∘ r) ∘ R.act) z - d₀) =
          fun z => k * (F ∘ r') z + (-1) * (TranslationODE.Spatial.logarithm (F ∘ r) ∘ R.act) z + (-d₀) by
          funext z; ring,
        grad_affine hFd hbd]
      ext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    have hq_ne : q y ≠ 0 := by
      have := hGeq (mem_image_of_mem r hyU)
      change G (r' y) = l * exp (-k * F (r' y)) at this
      rw [show q y = G (r' y) from rfl,this]
      exact mul_ne_zero hl (exp_pos _).ne'
    let α := (c₁ + c₂ * k) / (-k * q y)
    let β := -c₂
    have hsp : gradient s' y = α • gradient q y + β • gradient P y := by
      rw [hgr_eq,show (F ∘ r) ∘ R.act = F ∘ r' from rfl,hFq,hFP]
      ext i
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,α,β]
      have hkne := mul_ne_zero (neg_ne_zero.mpr hk) hq_ne
      field_simp; ring
    have horth := hs'q y hyB
    rw [hsp,add_dotProduct,smul_dotProduct,smul_dotProduct,hqq y hyB,hPq y hyB] at horth
    simp only [smul_eq_mul] at horth
    let D : ℝ := 1 + k ^ 2 * q y ^ 2 * exp (2 * P y)
    have hD_pos : 0 < D := by unfold D; positivity
    have hrel : α * D = β * (k ^ 2 * q y * exp (2 * P y)) := by
      have hexp : exp (2 * P y) * exp (-2 * P y) = 1 := by
        rw [← Real.exp_add]; norm_num
      unfold D
      linear_combination exp (2 * P y) * horth - α * hexp
    have hpar : gradient s' y = (β / D) • gradient t y := by
      rw [hsp,hgrad_t y hyB]
      have hDne := hD_pos.ne'
      ext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,D] at hrel ⊢
      field_simp
      linear_combination hrel * gradient q y i
    rw [hpar,map_smul,LinearMap.smul_apply,cross_self,smul_zero]
  have hcross_B : ∀ y ∈ B', ∀ i : Fin 3, (gradient s' y ⨯₃ gradient t y) i = 0 := by
    intro y hy i
    refine TranslationODE.Spatial.extend_real (preconnected_ball _ _) (mem_ball hρ')
      (open_ball _ _) hU'sub
      (fun z hz => anaCoord (anaCross (anaGrad (hs'_ana z hz)) (anaGrad (ht_ana z hz))) i)
      (fun _ _ => analyticAt_const)
      (fun z hz => by simpa using congrFun (hcross_U z hz) i) hy
  obtain ⟨Ψ,hΨ⟩ := TranslationODE.Spatial.analytic_change (open_ball _ _) (preconnected_ball _ _)
    hs'_ana hs'_ne ht_ana ht_ne (fun y hy =>
      parallel (funext (hcross_B y hy)) (hs'_ne y hy))
  refine ⟨R,k,Θ,hk,?_⟩
  rw [hB']
  refine ⟨hΘ_branch,?_⟩
  intro y hy z hz
  change (r' y = r' z ∧ s' y = s' z) ↔ (Helix.scaled k Θ y = Helix.scaled k Θ z ∧ P y = P z)
  rw [← hq_scaled]
  constructor
  · rintro ⟨hr_eq,hs_eq⟩
    have hq_eq : q y = q z := congrArg G hr_eq
    have ht_eq : t y = t z := by
      rw [hΨ.identity hy,hΨ.identity hz,Function.comp_apply,Function.comp_apply,hs_eq]
    refine ⟨hq_eq,slice_injective k (q y) ?_⟩
    simpa only [t,hq_eq] using ht_eq
  rintro ⟨hq_eq,hP_eq⟩
  have hr_eq : r' y = r' z :=
    hG.inj (mem_image_of_mem r (hB'.symm.subset hy))
      (mem_image_of_mem r (hB'.symm.subset hz)) hq_eq
  have ht_eq : t y = t z := by simp only [t,hq_eq,hP_eq]
  have hs_eq : s' y = s' z := by
    rw [hΨ.identity hy,hΨ.identity hz,Function.comp_apply,Function.comp_apply] at ht_eq
    exact hΨ.injective (mem_image_of_mem s' hy) (mem_image_of_mem s' hz) ht_eq
  exact ⟨hr_eq,hs_eq⟩

end Spatial
end Moving
end Heat.Flows
