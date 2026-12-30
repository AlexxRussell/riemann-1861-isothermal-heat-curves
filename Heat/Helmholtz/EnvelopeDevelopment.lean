module

public import Heat.Helmholtz.EnvelopeMoving

@[expose] public section

/-! The common support law and all curved envelopes extend through any
connected open patch on which the slope remains a regular parameter. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}

open Bivariate Snapshot

variable {B : Set Point} {I : Set ℝ} {a b w f g : Scalar} {u : ℝ → Scalar} {t s : ℝ}
    {N : Labels → Point} {A : Labels → ℝ}


variable {P P' A₁ A₂ A₃ D₁ D₂ D₃ : ℝ → ℝ} {U : Set Point}

lemma Moving.data (h : Moving B a b f g x) :
    OpenLabel (slope f g) x ∧ ∃ P : ℝ → ℝ, AnalyticAt ℝ P (slope f g x) ∧
      lineHeight f g =ᶠ[𝓝 x] P ∘ slope f g ∧
      ∀ w, Space B a b w → ∃ A₁ A₂ A₃, Law f g w x P A₁ A₂ A₃ := by
  obtain ⟨hr,T,P,hT,_,hp,hq,he⟩ := h.chart
  have hn := (anaCoord (anaWedge h.hf h.hg) 0).continuousAt.eventually_ne h.pivot
  have hh : slope f g =ᶠ[𝓝 x] T ∘ pair f g := by
    filter_upwards [hq,hn] with y hy hy'
    rw [slope,hy,Function.comp_apply]
    field_simp
  have hm : Submersion f g x := ⟨h.hf,h.hg,hr⟩
  have ho : OpenLabel (slope f g) x := by
    refine ⟨(slope_ana h.hf h.hg h.pivot).continuousAt,fun Q hQ => ?_⟩
    rw [hh.eq_of_nhds]
    apply hT.recover
    apply hm.recover
    filter_upwards [hh,hQ] with y hy hy'
    change Q ((T ∘ pair f g) y)
    rwa [← hy]
  refine ⟨ho,P,?_,?_,fun w hw => ?_⟩
  · rw [hh.eq_of_nhds]
    exact hp.ana
  · filter_upwards [hh,hm.pair_cont.eventually hp.eqn] with y hy hy'
    rw [lineHeight,Function.comp_apply,hy]
    exact hy'
  obtain ⟨F,hF,hf,hc⟩ := he w hw
  exact lift_law hm hT hp hh hF hf hc

lemma Family.congr {r : ℝ} (h : Family P A₁ A₂ A₃ r) (hp : P =ᶠ[𝓝 r] P')
    (e₁ : A₁ =ᶠ[𝓝 r] D₁) (e₂ : A₂ =ᶠ[𝓝 r] D₂) (e₃ : A₃ =ᶠ[𝓝 r] D₃) :
    Family P' D₁ D₂ D₃ r := by
  refine ⟨h.first.congr e₁,h.second.congr e₂,h.third.congr e₃,?_,?_⟩
  · filter_upwards [h.slope,e₁.deriv,e₂.deriv] with q hq hq' hq''
    rwa [← hq',← hq'']
  filter_upwards [h.height,hp,e₁.deriv,e₃.deriv] with q hq hh hq' hq''
  rwa [← hh,← hq',← hq'']

lemma compare_profiles (hr : OpenLabel f x) (ho : IsOpen U) (hx : x ∈ U)
    (hf : w =ᶠ[𝓝 x] P ∘ f) (hg : ∀ y ∈ U, w y = P' (f y)) :
    P =ᶠ[𝓝 (f x)] P' := by
  apply hr.recover (fun q => P q = P' q)
  filter_upwards [ho.mem_nhds hx,hf] with y hy hy'
  exact hy'.symm.trans (hg _ hy)

def Developed (B U : Set Point) (a b f g : Scalar) : Prop :=
  AnalyticOnNhd ℝ (slope f g) U ∧ IsOpen (slope f g '' U) ∧
    ∃ P, AnalyticOnNhd ℝ P (slope f g '' U) ∧
      (∀ y ∈ U, f y + slope f g y*g y = P (slope f g y)) ∧
      ∀ w, Space B a b w → ∃ A₁ A₂ A₃ : ℝ → ℝ,
        (∀ r ∈ slope f g '' U, Family P A₁ A₂ A₃ r) ∧
        ∀ y ∈ U, w y = f y*A₁ (slope f g y)+g y*A₂ (slope f g y)+A₃ (slope f g y)

theorem develop (ho : IsOpen U) (hc : IsPreconnected U)
    (h : ∀ x ∈ U, Moving B a b f g x) : Developed B U a b f g := by
  have hr := fun x hx => (h x hx).data.1
  have hl : ∀ x ∈ U, LocalProfile (slope f g) (lineHeight f g) x := by
    intro x hx
    obtain ⟨P,hP,he,_⟩ := (h x hx).data.2
    exact ⟨P,hP,he⟩
  obtain ⟨P,hP,he⟩ := glue ho hc hr hl
  refine ⟨fun x hx => slope_ana (h x hx).hf (h x hx).hg (h x hx).pivot,
    ?_,P,hP,he,fun w hw => ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (hr x hx).recover (fun t => t ∈ slope f g '' U)
      ((ho.eventually_mem hx).mono fun _ hy => mem_image_of_mem _ hy)
  have hm (x) (hx : x ∈ U) : ∃ Q, lineHeight f g =ᶠ[𝓝 x] Q ∘ slope f g ∧
      ∃ A₁ A₂ A₃, Law f g w x Q A₁ A₂ A₃ := by
    obtain ⟨Q,_,e,h'⟩ := (h x hx).data.2
    exact ⟨Q,e,h' w hw⟩
  obtain ⟨D₁,_,e₁⟩ := glue (w:=left f g w) ho hc hr (by
    intro x hx
    obtain ⟨_,_,A,_,_,e⟩ := hm x hx
    exact ⟨A,e.family.first,e.first⟩)
  obtain ⟨D₂,_,e₂⟩ := glue (w:=right f g w) ho hc hr (by
    intro x hx
    obtain ⟨_,_,_,A,_,e⟩ := hm x hx
    exact ⟨A,e.family.second,e.second⟩)
  obtain ⟨D₃,_,e₃⟩ := glue (w:=offset f g w) ho hc hr (by
    intro x hx
    obtain ⟨_,_,_,_,A,e⟩ := hm x hx
    exact ⟨A,e.family.third,e.third⟩)
  refine ⟨D₁,D₂,D₃,?_,fun y hy => ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨Q,hQ,A₁,A₂,A₃,e⟩ := hm x hx
    exact e.family.congr (compare_profiles (hr x hx) ho hx hQ he)
      (compare_profiles (hr x hx) ho hx e.first e₁)
      (compare_profiles (hr x hx) ho hx e.second e₂)
      (compare_profiles (hr x hx) ho hx e.third e₃)
  rw [← e₁ y hy,← e₂ y hy,← e₃ y hy,offset]
  ring

end Envelope

end Heat.Helmholtz.Fiber
