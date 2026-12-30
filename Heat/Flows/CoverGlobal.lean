module

public import Heat.Flows.CoverLine

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! The first global obstruction. Local labels on a covering space
carry a spanning flow, whereas every spatially analytic solution
on the full quotient belongs to a stationary two-dimensional space. -/

namespace Cover
open Quadratic

variable {I : Set ℝ} {u : ℝ → Scalar} {t : ℝ}

theorem snapshot (hi : IsOpen I) (hu : CaloricOn domain I u)
    (hb : ∀ s ∈ I, basicOnFibres a b domain (u s))
    (ha : ∀ s ∈ I, AnalyticOnNhd ℝ (u s) domain) (ht : t ∈ I) :
    ∃ d c : ℝ, ∀ x ∈ domain, u t x = d*p x + c := by
  obtain ⟨F,hf⟩ := slice_exists domain_open hi hu hb ht
  obtain ⟨d,c,he⟩ := horizontal_affine hf
  have hh : ∀ᶠ w in 𝓝 (0 : Point), (w 0)^2 + (w 1)^2 < 1 :=
    (show ContinuousAt (fun w : Point => (w 0)^2 + (w 1)^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have hz : ∀ᶠ w in 𝓝 (0 : Point), z w ∈ J :=
    (harmonic_z.1.continuous.continuousAt).eventually (isOpen_Ioo.mem_nhds source)
  have hp : ∀ᶠ w in 𝓝 (0 : Point), F ![p w,0] = d*p w+c :=
    (analytic_p 0).continuousAt.eventually (by simpa [p,Separation.a] using he)
  have he' : u t =ᶠ[𝓝 (0 : Point)] fun w => d*p w+c := by
    filter_upwards [hh,hz,hp] with w hw hzw hpw
    have hw' : line (w 0) (w 1) (z w) = w := by funext i; fin_cases i <;> rfl
    have h₁ := on_line hw hi hu hb ha t ht _ hzw
    rw [hw',hf.value _ (line_mem hw source)] at h₁
    exact h₁.trans hpw
  have harr : AnalyticOnNhd ℝ (fun w => d*p w+c) domain :=
    fun w _ => (analyticAt_const.mul (analytic_p w)).add analyticAt_const
  exact ⟨d,c,fun _ hx => (ha t ht).eqOn_of_preconnected_of_eventuallyEq harr
    (preconnected_ball _ _) at_zero he' hx⟩

lemma harmonic_affine (d c : ℝ) (x : Point) :
    laplacian (fun w => d*p w+c) x = 0 := by
  simpa [p,Separation.mode_a.2] using
    lap_affine (p := x) Separation.mode_a.1.contDiffAt harmonic_z.1.contDiffAt d 0 c

lemma gradient_affine (d c : ℝ) (x : Point) :
    gradient (fun w => d*p w+c) x = d • gradient p x := by
  simpa [p] using grad_affine (p := x)
    (Separation.mode_a.1.differentiable (by decide) x)
    (harmonic_z.1.differentiable (by decide) x) d 0 c

theorem stationary (hi : IsOpen I) (hu : CaloricOn domain I u)
    (hb : ∀ s ∈ I, basicOnFibres a b domain (u s))
    (ha : ∀ s ∈ I, AnalyticOnNhd ℝ (u s) domain) (ht : t ∈ I)
    {x : Point} (hx : x ∈ domain) : HasDerivAt (fun s => u s x) 0 t := by
  obtain ⟨d,c,he⟩ := snapshot hi hu hb ha ht
  have hh : u t =ᶠ[𝓝 x] fun w => d*p w+c := by
    filter_upwards [domain_open.mem_nhds hx] with w hw
    exact he w hw
  exact (hu t ht x hx).2.congr_deriv ((lap_congr hh).trans (harmonic_affine d c x))


theorem classification (hi : IsOpen I) (hc : IsPreconnected I) (hn : I.Nonempty) :
    CaloricOn domain I u ∧ (∀ s ∈ I, basicOnFibres a b domain (u s)) ∧
      (∀ s ∈ I, AnalyticOnNhd ℝ (u s) domain) ↔
    ∃ d c : ℝ, ∀ t ∈ I, ∀ x ∈ domain, u t x = d*p x+c := by
  constructor
  · rintro ⟨hu,hb,ha⟩
    obtain ⟨s,hs⟩ := hn
    obtain ⟨d,c,he⟩ := snapshot hi hu hb ha hs
    refine ⟨d,c,fun t ht x hx => ?_⟩
    exact (constant_on_interval hi hc (fun _ hr => stationary hi hu hb ha hr hx)
      _ ht _ hs).trans (he _ hx)
  rintro ⟨d,c,he⟩
  have hh (s) (hs : s ∈ I) (x) (hx : x ∈ domain) :
      u s =ᶠ[𝓝 x] fun w => d*p w+c := by
    filter_upwards [domain_open.mem_nhds hx] with w hw
    exact he s hs w hw
  have ha (s) (hs : s ∈ I) : AnalyticOnNhd ℝ (u s) domain := by
    intro x hx
    exact ((analyticAt_const.mul (analytic_p x)).add analyticAt_const).congr (hh s hs x hx).symm
  refine ⟨?_,?_,ha⟩
  · intro s hs x hx
    refine ⟨(ha s hs _ hx).contDiffAt,?_⟩
    rw [lap_congr (hh s hs _ hx),harmonic_affine]
    apply (hasDerivAt_const s (d*p x+c)).congr_of_eventuallyEq
    filter_upwards [hi.mem_nhds hs] with w hw
    exact he _ hw _ hx
  · intro s hs x hx y hy heq
    have hf : x ∈ fibre a b domain y := ⟨hx,pair_eq_iff.mp heq⟩
    rw [he s hs x hx,he s hs y hy,(lifts hf).1]

theorem no_spanning (hi : IsOpen I) (hu : CaloricOn domain I u)
    (hb : ∀ s ∈ I, basicOnFibres a b domain (u s))
    (ha : ∀ s ∈ I, AnalyticOnNhd ℝ (u s) domain)
    {x : Point} (hx : x ∈ domain) : ¬ Spanning u I x := by
  have hn : gradient p x ≠ 0 := by
    intro h
    apply base_regular x
    rw [h,map_zero,LinearMap.zero_apply]
  apply no_span_line hn
  intro s hs
  obtain ⟨d,c,he⟩ := snapshot hi hu hb ha hs
  have hh : u s =ᶠ[𝓝 x] fun w => d*p w+c := by
    filter_upwards [domain_open.mem_nhds hx] with w hw
    exact he w hw
  exact ⟨d,(grad_congr hh).trans (gradient_affine d c x)⟩

end Cover
end Heat.Flows
