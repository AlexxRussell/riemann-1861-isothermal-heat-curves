module

public import Heat.Flows.ObliqueRelations

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {R S T₀ : Row} {K : Data}

variable {N : Relations}

lemma Relations.smooth.near (h : N.smooth s) : ∀ᶠ t in 𝓝 s, N.smooth t := by
  obtain ⟨hp,ht,hm,hn,hl⟩ := h
  filter_upwards [hp.eventually_analyticAt,ht.eventually_analyticAt,hm.eventually_analyticAt,
    hn.eventually_analyticAt,hl.eventually_analyticAt] with t h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

structure Region (B : Set Point) (b : Scalar) (N : Relations) : Prop extends Patch B b where
  smooth : ∀ y ∈ B, N.smooth (b y)
  mix : ∀ y ∈ B, N.m (b y) ≠ 0
  laws : ∀ y ∈ B, N.laws b y

lemma Region.restrict (h : Region B b N) (ho : IsOpen U) (hs : U ⊆ B) : Region U b N :=
  ⟨patch h.toPatch ho hs,fun _ hy => h.smooth _ (hs hy),fun _ hy => h.mix _ (hs hy),
    fun _ hy => h.laws _ (hs hy)⟩

lemma gauge_local (h : K.analytic s) (hm : K.mix s ≠ 0) :
    ∃ (J : Set ℝ) (H G : ℝ → ℝ), IsOpen J ∧ s ∈ J ∧ Gauge J K.β H ∧
      (K.convert H G).smooth (H s) ∧ (K.convert H G).m (H s) ≠ 0 ∧
      ∀ᶠ z in 𝓝 s, G (H z) = z := by
  obtain ⟨δ,hd,he⟩ := Metric.mem_nhds_iff.mp h.1.eventually_analyticAt
  let J := Metric.ball s δ
  have hs : s ∈ J := Metric.mem_ball_self hd
  have hc : AnalyticOnNhd ℝ K.β J := fun _ hz => he hz
  obtain ⟨H,hH⟩ := gauge Metric.isOpen_ball (convex_ball _ _).isPreconnected hs hc
  have ha := hH.analytic _ hs
  have hh := (hH.positive _ hs).ne'
  let G := ha.hasStrictDerivAt.localInverse _ _ _ hh
  have hg : AnalyticAt ℝ G (H s) := ha.analyticAt_localInverse hh
  have hi : ∀ᶠ z in 𝓝 s, G (H z) = z := ha.hasStrictDerivAt.eventually_left_inverse hh
  refine ⟨J,H,G,Metric.isOpen_ball,hs,hH,convert_smooth h ha hh hg hi.self_of_nhds,?_,hi⟩
  change K.mix (G (H s)) / deriv H (G (H s)) ≠ 0
  rw [hi.self_of_nhds]
  exact div_ne_zero hm hh

lemma Drift.normalize (h : Drift B b C D) (hx : x ∈ B) (hc : step e₁ C (pair r b x) ≠ 0) :
    ∃ (U : Set Point) (H : ℝ → ℝ) (N : Relations), U ⊆ B ∧ IsConnected U ∧
      AnalyticOnNhd ℝ H (b '' U) ∧ (∀ z ∈ b '' U, 0 < deriv H z) ∧ Region U (H ∘ b) N := by
  obtain ⟨K,y,hy,ha,hm,hk⟩ := h.local_data hx hc
  obtain ⟨J,H,G,ho,hs,hH,hn,hv,hi⟩ := gauge_local ha hm
  have hb := (h.second _ hy).continuousAt
  have hh := (hH.analytic _ hs).continuousAt.comp hb
  obtain ⟨U,hu,hp,h₀,hq⟩ := neighborhood_ball
    ((h.dom.eventually_mem hy).and ((hb.eventually (ho.eventually_mem hs)).and
      (hk.and ((hb.eventually hi).and ((hh.eventually hn.near).and
        (hh.eventually (hn.2.2.1.continuousAt.eventually_ne hv)))))))
  have h₁ : U ⊆ B := fun _ hz => (hq _ hz).1
  have h₂ : b '' U ⊆ J := by rintro _ ⟨z,hz,rfl⟩; exact (hq z hz).2.1
  have hd (s) (hs : s ∈ b '' U) := hH.positive _ (h₂ hs)
  have ht := hH.analytic.mono h₂
  have hP := patch h.toPatch hu h₁
  refine ⟨U,H,K.convert H G,h₁,⟨⟨y,h₀⟩,hp⟩,ht,hd,⟨(hP.change ht hd).1,hP.positive⟩,
    fun _ hz => (hq _ hz).2.2.2.2.1,fun _ hz => (hq _ hz).2.2.2.2.2,?_⟩
  intro z hz
  obtain ⟨hB,hJ,hc',he,_⟩ := hq _ hz
  exact convert_laws hc' (h.second _ hB) (hH.analytic _ hJ) (hH.positive _ hJ).ne'
    (hH.equation _ hJ) he

end Oblique
end Circular
end Transnormal
end Heat.Flows
