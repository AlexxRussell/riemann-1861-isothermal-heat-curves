module

public import Heat.Flows.ObliqueRegular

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

variable {R S T₀ : Row}

lemma radial_constant (hb : AnalyticAt ℝ b x) (hc : AnalyticAt ℝ c (b x))
    (he : verticalSq b =ᶠ[𝓝 x] c ∘ b) (hn : coordinate 2 b x ≠ 0) :
    axial b x = deriv c (b x) / 2 := by
  have hz := coord_congr he 2
  have hv : AnalyticAt ℝ (coordinate 2 b) x := anaCoord (anaGrad hb) 2
  unfold verticalSq at hz
  rw [coord_square hv.contDiffAt,coord_scalar hb.differentiableAt hc.differentiableAt] at hz
  apply (eq_div_iff two_ne_zero).mpr
  unfold axial
  apply mul_left_cancel₀ hn
  linear_combination hz

lemma locked (h : Patch B b) (hx : x ∈ B)
    (ht : ∀ᶠ y in 𝓝 x, Triple R S T₀ b y)
    (ha : ∀ᶠ y in 𝓝 x, axial b y = d (b y))
    (hv : ∀ᶠ y in 𝓝 x, verticalSq b y = c (b y)) : False := by
  apply h.variation hx
  filter_upwards [ht,ha,hv] with y hy ha' hv' hr he
  exact ht.self_of_nhds.width hy (h.positive _ hx) hr he
    (by rw [ha',he,ha.self_of_nhds]) (by rw [hv',he,hv.self_of_nhds])

lemma free (h : Patch B b) (hx : x ∈ B) (hh : Triple R S T₀ b x)
    (hc : AnalyticAt ℝ c (b x)) (he : verticalSq b =ᶠ[𝓝 x] c ∘ b) : False := by
  have hv := hh.near (h.second _ hx).continuousAt
  by_cases hz : coordinate 2 b =ᶠ[𝓝 x] 0
  · refine locked (d := fun _ => 0) h hx hv ?_ he
    filter_upwards [eventually_eventually_nhds.mpr hz] with y hy
    rw [axial,coord_congr hy 2]
    simp [coordinate]
  have hc' := (h.second _ hx).continuousAt.eventually hc.eventually_analyticAt
  have hg := (h.dom.eventually_mem hx).and (hv.and (hc'.and (eventually_eventually_nhds.mpr he)))
  have hn : ∃ y ∈ B, Triple R S T₀ b y ∧ AnalyticAt ℝ c (b y) ∧
      verticalSq b =ᶠ[𝓝 y] c ∘ b ∧ coordinate 2 b y ≠ 0 := by
    by_contra! hf
    exact hz (hg.mono fun _ hy => hf _ hy.1 hy.2.1 hy.2.2.1 hy.2.2.2)
  obtain ⟨y,hy,ht,ha,hv',hn'⟩ := hn
  have hb := h.second _ hy
  have hd : AnalyticAt ℝ (coordinate 2 b) y := anaCoord (anaGrad hb) 2
  refine locked (d := fun s => deriv c s / 2) h hy (ht.near hb.continuousAt) ?_ hv'
  filter_upwards [h.dom.mem_nhds hy,hb.continuousAt.eventually ha.eventually_analyticAt,
    eventually_eventually_nhds.mpr hv',hd.continuousAt.eventually_ne hn'] with z hz' h₁ h₂ h₃
  exact radial_constant (h.second _ hz') h₁ h₂ h₃

theorem Drift.regular (h : Drift B b C D) (hx : x ∈ B) (hc : step e₁ C (pair r b x) ≠ 0) :
    ∃ y ∈ B, ∃ R S T₀, Triple R S T₀ b y ∧ det R S T₀ (b y) ≠ 0 := by
  obtain ⟨R,S,T₀,ht⟩ := h.triple hx hc
  by_contra! he
  have hd := he _ hx _ _ _ ht
  let c := fun s => -rest R S T₀ s / top R S T₀ s
  have ha : AnalyticAt ℝ c (b x) := ht.rest_analytic.neg.div ht.top_analytic (ht.nonsingular hd)
  apply free h.toPatch hx ht ha
  filter_upwards [h.dom.mem_nhds hx,ht.near (h.second _ hx).continuousAt] with y hy hh
  exact hh.singular (he _ hy _ _ _ hh)

end Oblique
end Circular
end Transnormal
end Heat.Flows
