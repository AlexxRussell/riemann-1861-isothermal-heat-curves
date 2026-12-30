module

public import Heat.Helmholtz.ChainAgreement

@[expose] public section

/-! Continuation preserves the three pair ranks and the five-class partition, including at nonordinary points. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {o x y p : Point} {B U : Set Point} {μ ν σ R : ℝ}
  {P Q T S : Jets} {a b c f g : Scalar}

variable {A D E : Scalar}

lemma Site.pair (hu : Site U o) (hb : Site B o) (hA : AnalyticOnNhd ℝ A U)
    (hD : AnalyticOnNhd ℝ D U) (ha : AnalyticOnNhd ℝ a B) (hd : AnalyticOnNhd ℝ b B)
    (hf : A =ᶠ[𝓝 o] a) (hg : D =ᶠ[𝓝 o] b) :
    (Active U A D ↔ Active B a b) ∧ pairRank U A D = pairRank B a b := by
  refine ⟨hu.compare hb (fun x hx => anaTangent (hA x hx) (hD x hx))
    (fun x hx => anaTangent (ha x hx) (hd x hx)) (tangent_eq hf hg),?_⟩
  have e₁ : first A D =ᶠ[𝓝 o] first a b := Z_eq hf hg (gram_eq hf hg)
  have e₂ : second A D =ᶠ[𝓝 o] second a b := Z_eq hf hg e₁
  have e₃ : third A D =ᶠ[𝓝 o] third a b := Z_eq hf hg e₂
  have ew : wedge A D =ᶠ[𝓝 o] wedge a b := by
    filter_upwards [e₁,e₂] with x hx hy
    rw [wedge,wedge,hx,hy]
  have ev : volume A D =ᶠ[𝓝 o] volume a b := by
    filter_upwards [ew,e₃] with x hx hy
    rw [Helmholtz.volume,Helmholtz.volume,hx,hy]
  have h₁ := hu.compare hb (fun x hx => anaFirst (hA x hx) (hD x hx))
    (fun x hx => anaFirst (ha x hx) (hd x hx)) e₁
  have hw := hu.compare hb (fun x hx => anaWedge (hA x hx) (hD x hx))
    (fun x hx => anaWedge (ha x hx) (hd x hx)) ew
  have hv := hu.compare hb (fun x hx => anaVolume (hA x hx) (hD x hx))
    (fun x hx => anaVolume (ha x hx) (hd x hx)) ev
  unfold pairRank
  by_cases h : HasNonzero U (Helmholtz.volume A D)
  · rw [ite_eq_left h,ite_eq_left (hv.mp h)]
  rw [ite_eq_right h,ite_eq_right (mt hv.mpr h)]
  by_cases h : HasNonzero U (wedge A D)
  · rw [ite_eq_left h,ite_eq_left (hw.mp h)]
  rw [ite_eq_right h,ite_eq_right (mt hw.mpr h)]
  by_cases h : HasNonzero U (first A D)
  · rw [ite_eq_left h,ite_eq_left (h₁.mp h)]
  rw [ite_eq_right h,ite_eq_right (mt h₁.mpr h)]

theorem same_class (hu : Site U o) (hb : Site B o)
    (h : Triple U A D E μ ν σ) (g : Triple B a b c μ ν σ) (hm : Matches o a b c A D E) :
    pairRank U A D = pairRank B a b ∧ pairRank U D E = pairRank B b c ∧
    pairRank U E A = pairRank B c a ∧ genericRank U A D E = genericRank B a b c ∧
    ∀ i, Belongs U A D E i ↔ Belongs B a b c i := by
  have hA := Reg.eigen_analytic hu.isOpen h.first
  have hD := Reg.eigen_analytic hu.isOpen h.second
  have hE := Reg.eigen_analytic hu.isOpen h.third
  have ha := Reg.eigen_analytic hb.isOpen g.first
  have hd := Reg.eigen_analytic hb.isOpen g.second
  have he := Reg.eigen_analytic hb.isOpen g.third
  obtain ⟨f₁,r₁⟩ := hu.pair hb hA hD ha hd hm.1 hm.2.1
  obtain ⟨f₂,r₂⟩ := hu.pair hb hD hE hd he hm.2.1 hm.2.2
  obtain ⟨f₃,r₃⟩ := hu.pair hb hE hA he ha hm.2.2 hm.1
  have hr : genericRank U A D E = genericRank B a b c := by rw [genericRank,genericRank,r₁,r₂,r₃]
  refine ⟨r₁,r₂,r₃,hr,?_⟩
  intro i
  cases i <;> simp only [Belongs,RankCase,Varying,IndependentPairs,f₁,f₂,f₃,hr,
    hu.fixed hb hA ha hm.1,hu.fixed hb hD hd hm.2.1,hu.fixed hb hE he hm.2.2]

end Heat.Helmholtz.Taylor
