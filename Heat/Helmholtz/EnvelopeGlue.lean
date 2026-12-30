module

public import Heat.Helmholtz.Partition

@[expose] public section

/-! Single real analytic labels have no monodromy along a connected
regular region. Distinct components of the same level need no separate
connectedness assumption. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {X : Type*} [TopologicalSpace X] {x y z : X} {S : Set X} {r w : X → ℝ}

structure OpenLabel (r : X → ℝ) (x : X) : Prop where
  cont : ContinuousAt r x
  recover : ∀ P : ℝ → Prop, (∀ᶠ y in 𝓝 x, P (r y)) → ∀ᶠ t in 𝓝 (r x), P t

def LocalProfile (r w : X → ℝ) (x : X) : Prop :=
  ∃ f : ℝ → ℝ, AnalyticAt ℝ f (r x) ∧ w =ᶠ[𝓝 x] f ∘ r

def Common (r w : X → ℝ) (x y : X) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ IsPreconnected U ∧ r x ∈ U ∧ r y ∈ U ∧
    ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f U ∧ w =ᶠ[𝓝 x] f ∘ r ∧ w =ᶠ[𝓝 y] f ∘ r

lemma Common.symm (h : Common r w x y) : Common r w y x := by
  obtain ⟨U,ho,hc,hx,hy,f,hf,ex,ey⟩ := h
  exact ⟨U,ho,hc,hy,hx,f,hf,ey,ex⟩

lemma Common.trans (h : Common r w x y) (h' : Common r w y z)
    (hx : OpenLabel r x) (hy : OpenLabel r y) (hz : OpenLabel r z) :
    Common r w x z := by
  classical
  obtain ⟨U,ho,hc,hx',hy',f,hf,ex,ey⟩ := h
  obtain ⟨V,ho',hc',hy'',hz',g,hg,ey',ez⟩ := h'
  have hh : f =ᶠ[𝓝 (r y)] g :=
    hy.recover (fun t => f t = g t) (ey.symm.trans ey')
  have he : EqOn f g (U ∩ V) := (hf.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hg.mono inter_subset_right) (hc.ordConnected.inter hc'.ordConnected).isPreconnected
    ⟨hy',hy''⟩ hh
  let l (t : ℝ) := if t ∈ U then f t else g t
  have h₁ (t) (ht : t ∈ U) : f =ᶠ[𝓝 t] l :=
    (ho.eventually_mem ht).mono (fun _ h => (ite_eq_left h).symm)
  have h₂ (t) (ht : t ∈ V) : g =ᶠ[𝓝 t] l := by
    filter_upwards [ho'.mem_nhds ht] with s hs
    by_cases hu : s ∈ U
    · exact (he ⟨hu,hs⟩).symm.trans (ite_eq_left hu).symm
    exact (ite_eq_right hu).symm
  refine ⟨U ∪ V,ho.union ho',hc.union _ hy' hy'' hc',.inl hx',.inr hz',l,?_,
    ex.trans (hx.cont.eventually (h₁ _ hx')),ez.trans (hz.cont.eventually (h₂ _ hz'))⟩
  rintro t (ht|ht)
  · exact (hf t ht).congr (h₁ t ht)
  exact (hg t ht).congr (h₂ t ht)

lemma LocalProfile.common (hw : LocalProfile r w x) (hx : OpenLabel r x) :
    ∀ᶠ y in 𝓝 x, Common r w x y := by
  obtain ⟨f,hf,he⟩ := hw
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [hx.cont.eventually (Metric.ball_mem_nhds (r x) hε),
    eventually_eventually_nhds.mpr he] with y hy ey
  exact ⟨_,Metric.isOpen_ball,(convex_ball _ _).isPreconnected,Metric.mem_ball_self hε,hy,
    f,fun _ ht => hU ht,he,ey⟩

theorem glue (ho : IsOpen S) (hc : IsPreconnected S) (hr : ∀ x ∈ S, OpenLabel r x)
    (hw : ∀ x ∈ S, LocalProfile r w x) :
    ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f (r '' S) ∧ ∀ x ∈ S, w x = f (r x) := by
  have hL : ∀ x ∈ S, ∀ y ∈ S, Common r w x y := by
    intro x hx y hy
    exact hc.induction₂ (Common r w)
      (fun z hz => eventually_nhdsWithin_of_eventually_nhds ((hw z hz).common (hr z hz)))
      (fun s t u hs ht hu h h' => h.trans h' (hr s hs) (hr t ht) (hr u hu))
      (fun _ _ _ _ h => h.symm) hx hy
  rcases S.eq_empty_or_nonempty with hS|⟨s,_⟩
  · exact ⟨fun _ => 0,analyticOnNhd_const,by simp [hS]⟩
  let : Nonempty X := ⟨s⟩
  have hP : ∀ t ∈ r '' S, ∃ y ∈ S, r y = t := fun _ ht => ht
  choose! pick hmem hval using hP
  let f := w ∘ pick
  have he (x) (hx : x ∈ S) : w x = f (r x) := by
    have hm := mem_image_of_mem r hx
    obtain ⟨_,_,_,_,_,g,_,hx',hy⟩ := hL x hx _ (hmem _ hm)
    change w x = w (pick (r x))
    rw [hx'.eq_of_nhds,hy.eq_of_nhds,Function.comp_apply,Function.comp_apply,hval _ hm]
  refine ⟨f,?_,he⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨g,hg,hx'⟩ := hw x hx
  apply hg.congr
  apply (hr x hx).recover (fun t => g t = f t)
  filter_upwards [ho.mem_nhds hx,hx'] with y hy he'
  exact he'.symm.trans (he _ hy)

end Envelope

end Heat.Helmholtz.Fiber
