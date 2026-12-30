module

public import Heat.Flows.CircularDirection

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
open Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

variable {θ : Scalar} {μ ν η ε : ℝ}
local notation "z₀" => Heat.Weighted.Z

variable {v : germs p}

structure Equations (v : germs p) (μ ν η ε : ℝ) : Prop where
  first : X (X v) = scalar p μ * v + scalar p η
  second : Y (Y v) = scalar p ν * v + scalar p ε

lemma Equations.compatible (h : Equations v μ ν η ε) : ν*η = μ*ε := by
  have he : Y (Y (X (X v))) = X (X (Y (Y v))) := by simp only [yx]
  rw [h.first,h.second] at he
  simp only [Y,X,diff_add,diff_mul,diff_scalar,zero_mul,zero_add,add_zero] at he
  change scalar p μ * Y (Y v) = scalar p ν * X (X v) at he
  rw [h.second,h.first] at he
  have hc : scalar p ν * scalar p η = scalar p μ * scalar p ε := by linear_combination -he
  exact ((Bivariate.eq_iff (p := p) (analyticAt_const (v := ν*η)) (analyticAt_const (v := μ*ε))).mp hc).self_of_nhds

lemma equations (h : Polar.Branch B θ) (hx : x ∈ B) (hs : SplitDrift B b μ ν η ε)
    (hf : AnalyticAt ℝ F (pair θ z₀ x)) (he : b =ᶠ[𝓝 x] F ∘ pair θ z₀) :
    Equations (Bivariate.atPoint hf) μ ν η ε := by
  have hc := pair_continuous (h.ana _ hx).continuousAt (z_analytic x).continuousAt
  have ht : ∀ᶠ p in 𝓝 (pair θ z₀ x),
      step e₁ (step e₁ F) p = μ * F p + η ∧ step e₂ (step e₂ F) p = ν * F p + ε := by
    apply recover_identity (P := fun p => step e₁ (step e₁ F) p = μ * F p + η ∧
      step e₂ (step e₂ F) p = ν * F p + ε) (h.ana _ hx) (z_analytic x) (regular_angle h hx)
    filter_upwards [h.dom.mem_nhds hx,hc.eventually hf.eventually_analyticAt,
      eventually_eventually_nhds.mpr he] with y hy hg hu
    rw [← angular_law h hy hg hu,← vertical_law h hy hg hu,hs.first _ hy,hs.second _ hy,hu.self_of_nhds]
    exact ⟨rfl,rfl⟩
  exact ⟨(Bivariate.eq_iff (step_analytic (step_analytic hf e₁) e₁)
      (((analyticAt_const (v := μ)).mul hf).add (analyticAt_const (v := η)))).mpr
      (ht.mono fun _ hz => hz.1),
    (Bivariate.eq_iff (step_analytic (step_analytic hf e₂) e₂)
      (((analyticAt_const (v := ν)).mul hf).add (analyticAt_const (v := ε)))).mpr
      (ht.mono fun _ hz => hz.2)⟩

lemma SplitDrift.compatible (hs : SplitDrift B b μ ν η ε) (h : Patch B b)
    (hg : Polar.Branch B θ) (hx : x ∈ B) : ν * η = μ * ε := by
  obtain ⟨F,hf,he⟩ := h.profile hg hx
  exact (equations hg hx hs hf he).compatible

end Circular
end Transnormal
end Heat.Flows
