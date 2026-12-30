module

public import Heat.Helmholtz.GramVariation
public import Heat.Flows.AnalyticProfile

@[expose] public section

/-! Analytic descent on a regular germ. This identifies a basic scalar
as an actual function of two labels on a neighbourhood, including
analyticity in the two independent label variables. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


variable {a b f : Scalar} {x : Point} {A : Field3}

lemma Submersion.factor (h : Submersion a b x) (hf : Basic (tangent a b) x f) :
    ∃ F : Labels → ℝ, AnalyticAt ℝ F (pair a b x) ∧ f =ᶠ[𝓝 x] F ∘ pair a b := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (h.near.and hf.near)
  have hc (p) (hp : p ∈ U) : RegularArc a b U p :=
    ⟨ho,hp,fun _ hy => (hU hy).1.aa,fun _ hy => (hU hy).1.ab,
      fun _ hy => (hU (on_arc hy).1).1.reg⟩
  have hb : basicOnArcs a b U f := by
    intro p hp y hy z hz
    have h₀ := (hc p hp).constant (f:=f)
      (fun _ hw => (hU (on_arc hw).1).2.ana)
      (fun _ hw => (hU (on_arc hw).1).2.zero)
    exact (h₀ y hy).trans (h₀ z hz).symm
  obtain ⟨F,_,he⟩ := local_profile ho hx h.aa.contDiffAt h.ab.contDiffAt h.reg hf.ana.contDiffAt hb
  obtain ⟨σ,hσ,hs,hq⟩ := Flows.analytic_section h.aa h.ab h.reg
  have ht : Tendsto σ (𝓝 (pair a b x)) (𝓝 x) := by simpa only [hσ] using hs.continuousAt.tendsto
  have ha : AnalyticAt ℝ f (σ (pair a b x)) := hσ.symm ▸ hf.ana
  refine ⟨F,(ha.comp hs).congr ?_,he⟩
  filter_upwards [ht.eventually he,hq] with z hz hz'
  exact hz.trans (congrArg F hz')

lemma Submersion.recover (h : Submersion a b x) {P : Labels → Prop}
    (hp : ∀ᶠ y in 𝓝 x, P (pair a b y)) : ∀ᶠ q in 𝓝 (pair a b x), P q := by
  obtain ⟨σ,hσ,hs,hq⟩ := Flows.analytic_section h.aa h.ab h.reg
  have ht : Tendsto σ (𝓝 (pair a b x)) (𝓝 x) := by simpa only [hσ] using hs.continuousAt.tendsto
  filter_upwards [ht.eventually hp,hq] with z hz hz'
  rwa [hz'] at hz

lemma Submersion.factor3 (h : Submersion a b x)
    (hA : ∀ i : Fin 3, Basic (tangent a b) x (fun y => A y i)) :
    ∃ F : Labels → Point, AnalyticAt ℝ F (pair a b x) ∧ A =ᶠ[𝓝 x] F ∘ pair a b := by
  choose F hF he using fun i => h.factor (hA i)
  refine ⟨fun z i => F i z,ContDiffAt.analyticAt (contDiffAt_pi.mpr fun i => (hF i).contDiffAt),?_⟩
  filter_upwards [eventually_all.mpr he] with y hy
  exact funext hy

end Heat.Helmholtz.Fiber
