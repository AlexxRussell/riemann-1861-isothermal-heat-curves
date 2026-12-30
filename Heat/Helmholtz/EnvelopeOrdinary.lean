module

public import Heat.Helmholtz.EnvelopeDevelopment

@[expose] public section

/-! An intrinsic ordinary locus for the moving envelope. It can be tested
by the Gram jets of the two chosen snapshots alone. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}

open Bivariate Snapshot

variable {B : Set Point} {I : Set ℝ} {a b w f g : Scalar} {u : ℝ → Scalar} {t s : ℝ}
    {N : Labels → Point} {A : Labels → ℝ}


def Ordinary (f g : Scalar) (x : Point) : Prop :=
  wedge f g x 0 ≠ 0 ∧ gradient (slope f g) x ≠ 0

lemma slope_entry (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hw : wedge f g x 0 ≠ 0)
    (hq : ∀ᶠ y in 𝓝 x, wedge f g y 1 = 2*T (pair f g y)*wedge f g y 0) :
    slope f g =ᶠ[𝓝 x] T ∘ pair f g := by
  filter_upwards [hq,(anaCoord (anaWedge hf hg) 0).continuousAt.eventually_ne hw]
    with y hy hy'
  rw [slope,hy,Function.comp_apply]
  field_simp

lemma Moving.ordinary (h : Moving B a b f g x) : Ordinary f g x := by
  obtain ⟨hr,T,_,hT,_,_,he,_⟩ := h.chart
  have hh := slope_entry h.hf h.hg h.pivot he
  refine ⟨h.pivot,fun hz => hT.reg ?_⟩
  rw [grad_congr hh,grad_chain h.hf.differentiableAt h.hg.differentiableAt
    hT.ana.differentiableAt] at hz
  exact (LinearIndependent.pair_iff.mp
    (crossProduct_ne_zero_iff_linearIndependent.mp hr) _ _ hz).1

lemma Sheet.ordinary (e : Sheet (u t) (u s) x N A) (h : System B I a b u)
    (ht : t ∈ I) (hs : s ∈ I) (hx : x ∈ B) (hn : ¬ IsAffine B a b (u t) (u s))
    (hr : Ordinary (u t) (u s) x) : Moving B a b (u t) (u s) x := by
  have ha := h.analytic _ ht _ hx
  have hb := h.analytic _ hs _ hx
  refine ⟨e.curved_branch h ht hs hx hn ?_,ha,hb,hr.1⟩
  intro hh
  have he := e.ruling h ht hs hx hn
  have he' : ∀ᶠ q in 𝓝 (pair (u t) (u s) x), step e₂ (Singular.tiltOf N) q =
      Singular.tiltOf N q * step e₁ (Singular.tiltOf N) q :=
    Germ.coe_eq.mp (congrArg Subtype.val he)
  have h₁ := he'.self_of_nhds
  rw [hh,mul_zero] at h₁
  have hm := slope_entry ha hb hr.1 (T:=Singular.tiltOf N)
    (e.near.mono fun _ hy => hy.ratio)
  apply hr.2
  rw [grad_congr hm,grad_chain ha.differentiableAt hb.differentiableAt
    e.chart.tilt.differentiableAt]
  unfold step at hh h₁
  rw [hh,h₁,zero_smul,zero_smul,add_zero]

lemma generic_ordinary (hf : AnalyticOnNhd ℝ f B) (hg : AnalyticOnNhd ℝ g B)
    (ho : IsOpen B) (hc : IsPreconnected B)
    (hz : ∀ y ∈ B, obstruction f g y = 0)
    (hm : ¬ ∃ c, Uniform B f g c) (h : Generic B (CurvedAt B a b f g)) :
    Generic B (Ordinary f g) := by
  have hw : HasNonzero B (fun y => wedge f g y 0) := by
    by_contra he
    apply hm
    refine ⟨0,fun y hy => ?_⟩
    have h₀ : wedge f g y 0 = 0 := zero_on he _ hy
    have h₁ : wedge f g y 1 = 0 := by
      simpa [obstruction,discriminant,h₀] using hz _ hy
    simp [h₁]
  have hh := generic_nonzero ho hc
    (fun y hy => anaCoord (anaWedge (hf y hy) (hg y hy)) 0) hw
  exact (h.and hh).imp (fun y hy e =>
    (show Moving B a b f g y from ⟨e.1,hf y hy,hg y hy,e.2⟩).ordinary)

end Envelope

end Heat.Helmholtz.Fiber
