module

public import Heat.Flows.SplitHorizontal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}


namespace Horizontal

theorem regularity (h : Horizontal U I F V) (hr : r ∈ proj 0 U)
    (h₀ : ∀ t ∈ I, ContDiffAt ℝ ∞ (fun s => V s r) t) :
    Good (proj 0 U) I V := by
  have H (t) (ht : t ∈ I) (s) (hs : s ∈ proj 0 U) :
      ContDiffAt ℝ ∞ (fun τ => V τ s) t := by
    apply ((h.increments ht hr hs).add (h₀ _ ht)).congr_of_eventuallyEq
    filter_upwards with τ
    simp
  constructor
  · rintro t ht _ ⟨z,hz,rfl⟩
    have hq : Function.update z 0 (z 0) ∈ U := by simpa using hz
    have hf := (h.good.spatial t ht _ hq).comp (update_analytic z 0 (z 0))
    have he : AnalyticAt ℝ (fun y => F t (Function.update z 0 y)-F t z+V t (z 0)) (z 0) :=
      (hf.sub analyticAt_const).add analyticAt_const
    apply he.congr
    filter_upwards [h.local_increment hz] with y hy
    exact (sub_eq_iff_eq_add.mp (hy.2 _ ht)).symm
  rintro t ht _ ⟨z,hz,rfl⟩
  have hq : Function.update z 0 (z 0) ∈ U := by simpa using hz
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1,Function.update z 0 p.2)) (t,z 0) :=
    contDiffAt_fst.prodMk ((update_analytic z 0 (z 0)).contDiffAt.comp (t,z 0) contDiffAt_snd)
  have hf := (h.good.joint t ht _ hq).comp (t,z 0) hs
  have hg := (h.good.time ht hz).comp (t,z 0) contDiffAt_fst
  have hw := (H t ht _ (mem_proj 0 hz)).comp (t,z 0) contDiffAt_fst
  apply ((hf.sub hg).add hw).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (h.interval.mem_nhds ht),
    continuousAt_snd.eventually (h.local_increment hz)] with p hp hy
  exact sub_eq_iff_eq_add.mp (hy.2 _ hp)

end Horizontal

theorem horizontal (ho : IsOpen U) (hc : IsPreconnected U) (hi : IsOpen I)
    (hf : Good U I F) (hs : s ∈ proj 0 U)
    (he : ∀ t ∈ I, ∀ z ∈ U, step e₁ (step e₂ (F t)) z = 0) :
    ∃ W, Good (proj 0 U) I W ∧ ∀ t ∈ I, ∀ z ∈ U, step e₁ (F t) z = deriv (W t) (z 0) := by
  have hd : Good U I (fun t => step e₁ (F t)) := hf.direction ho hi e₁
  have hd' : ∀ t ∈ I, ∀ z ∈ U, step (axis 1) (step e₁ (F t)) z = 0 := by
    intro t ht z hz
    have ha := hf.spatial t ht z hz
    rw [second_axis,step_second _ _ ha,
      (ha.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq,←step_second _ _ ha]
    exact he _ ht _ hz
  obtain ⟨V,hv,hp⟩ := factor_profile ho hc hi (show (0:Fin 2) ≠ 1 by decide) hd hd'
  have hC : IsPreconnected (proj 0 U) :=
    hc.image (pick 0) (continuous_apply 0).continuousOn
  have H : Horizontal U I F (anchored s V) := by
    refine ⟨ho,hc,hi,hf,?_⟩
    rintro t ht _ hx z hz rfl
    exact (primitive_deriv (proj_open 0 ho) hC hs (hv.spatial t ht).continuousOn hx).congr_deriv
      (hp t ht z hz).symm
  refine ⟨_,H.regularity hs ?_,fun _ ht _ hz => (H.slope _ ht _ (mem_proj 0 hz) _ hz rfl).deriv.symm⟩
  intro t _
  simp only [anchored,primitive_start]
  exact contDiffAt_const

end Split
end Heat.Flows
