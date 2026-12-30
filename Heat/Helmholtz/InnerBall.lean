module

public import Heat.Helmholtz.Growth

@[expose] public section

/-! An ordinary Euclidean ball persists under the fourth-coordinate lift.
Prescribing the cutoff as a smooth function of squared distance avoids any
loss in radius from replacing the Euclidean norm by a product norm. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

open Reg

variable {p : Point} {r R μ : ℝ} {a : E} {f : Scalar} {F : Field}

lemma base_in_ball {y : E} (hR : 0 < R) (hx : radius (embed p) y < R^2) :
    base y ∈ ball p R := by
  have he : radius (embed p) y =
      (y 0-p 0)^2 + (y 1-p 1)^2 + (y 2-p 2)^2 + (y 3)^2 := by
    simp [radius,Fin.sum_univ_succ,embed,add_assoc]
  rw [he] at hx
  exact ⟨hR,lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hx⟩

lemma harmonic_ball (hR : 0 < R) (h : EigenOn (ball p R) f μ) :
    ∃ g : ℝ → ℝ, g 0 = 1 ∧ ∀ y, radius (embed p) y < R^2 →
      ContDiffAt ℝ 2 (lift f g) y ∧ Reg.lap (lift f g) y = 0 := by
  obtain ⟨g,hg,h₀,he⟩ := auxiliary μ
  refine ⟨g,h₀,fun y hy => ?_⟩
  have hb := base_in_ball hR hy
  have hc := h.1.contDiffAt ((open_ball _ _).mem_nhds hb)
  refine ⟨(hc.comp y base_smooth.contDiffAt).mul
    (hg.contDiffAt.comp y (by fun_prop : ContDiffAt ℝ 2 (fun x : E => x 3) y)),?_⟩
  rw [lap_lift hc hg,he,h.2 _ hb]
  ring

lemma smooth_radius (a : E) : ContDiff ℝ 2 (radius a) := by
  unfold radius
  fun_prop

lemma radius_dist (a x : E) : dist x a ≤ √(radius a x) := by
  rw [dist_eq_norm]
  apply le_sqrt_of_sq_le
  simpa [radius] using norm_sq_le (x-a)

lemma inner_cutoff (hr : 0 < r) (hR : r < R)
    (h : ∀ y, radius a y < R^2 → ContDiffAt ℝ 2 F y ∧ Reg.lap F y = 0) :
    ∃ G : Field, ContDiff ℝ 2 G ∧ HasCompactSupport G ∧
      ∀ y, radius a y < r^2 → G y = F y ∧ y ∉ tsupport (Reg.lap G) := by
  obtain ⟨s,hs,hS⟩ := exists_between hR
  have hp := hr.trans hs
  let χ : ContDiffBump (0:ℝ) := ⟨r^2,s^2,by positivity,by gcongr⟩
  let G := fun y => χ (radius a y) * F y
  have he (y) (hy : s^2 ≤ radius a y) : G y = 0 := by
    unfold G
    rw [χ.zero_of_le_dist,zero_mul]
    rwa [dist_zero_right,Real.norm_of_nonneg (radius_nonneg _ _)]
  have hsmooth : ContDiff ℝ 2 G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : radius a y < R^2
    · exact ((χ.contDiff (n := 2)).comp (smooth_radius a)).contDiffAt.mul (h y hy).1
    apply (show ContDiffAt ℝ 2 (fun _ : E => (0:ℝ)) y from contDiffAt_const).congr_of_eventuallyEq
    have hlt : s^2 < radius a y := lt_of_lt_of_le (by gcongr : s^2 < R^2) (not_lt.mp hy)
    filter_upwards [(smooth_radius a).continuous.continuousAt.eventually (lt_mem_nhds hlt)]
      with z hz
    exact he z hz.le
  have hcomp : HasCompactSupport G := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a s)
    intro y hy
    have hh : radius a y < s^2 := lt_of_not_ge fun h' => hy (he _ h')
    exact (radius_dist a y).trans ((sqrt_lt' hp).mpr hh).le
  refine ⟨G,hsmooth,hcomp,fun y hy => ?_⟩
  have hj : ∀ᶠ z in 𝓝 y, radius a z < r^2 :=
    (smooth_radius a).continuous.continuousAt.eventually (gt_mem_nhds hy)
  have hgf : G =ᶠ[𝓝 y] F := by
    filter_upwards [hj] with z hz
    unfold G
    rw [χ.one_of_mem_closedBall,one_mul]
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (radius_nonneg _ _)]
    exact hz.le
  exact ⟨hgf.self_of_nhds,away_lap
    (hj.mono fun z hz => (h z (hz.trans (by gcongr : r^2 < R^2))).2) hgf⟩

theorem compact_lift (hr : 0 < r) (hR : r < R) (h : EigenOn (ball p R) f μ) :
    ∃ G : Field, ContDiff ℝ 2 G ∧ HasCompactSupport G ∧
      (∀ y ∈ tsupport (Reg.lap G), r^2 ≤ radius (embed p) y) ∧
      ∀ᶠ x in 𝓝 p, G (embed x) = f x := by
  obtain ⟨g,hg,h₁⟩ := harmonic_ball (hr.trans hR) h
  obtain ⟨G,hG,hc,h₂⟩ := inner_cutoff hr hR h₁
  refine ⟨G,hG,hc,fun y hy => le_of_not_gt (fun hh => (h₂ y hh).2 hy),?_⟩
  have hp : radius (embed p) (embed p) < r^2 := by
    simp [radius,sq_pos_of_pos hr]
  have hh := (smooth_radius (embed p)).continuous.continuousAt.comp (embed_analytic p).continuousAt
  filter_upwards [hh.eventually (gt_mem_nhds hp)] with x hx
  rw [(h₂ _ hx).1,lift,base_embed]
  change f x * g 0 = _
  rw [hg,mul_one]

end Heat.Helmholtz.Taylor
