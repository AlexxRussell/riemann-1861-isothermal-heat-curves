module

public import Heat.Flows.CircularProduct
public import Heat.Flows.CircularQuadratic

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

def Form (B : Set Point) (b θ : Scalar) (μ ν η ε : ℝ) : Prop :=
  (μ = 0 ∧ ν = 0 ∧ ∃ a₁ a₂ a₃ a₄ : ℝ, EqOn b
    (quadratic η ε a₁ a₂ a₃ a₄ ∘ pair θ z₀) B) ∨
  ((μ ≠ 0 ∨ ν ≠ 0) ∧ ∃ δ a₁ a₂ a₃ a₄ : ℝ, μ*δ+η = 0 ∧ ν*δ+ε = 0 ∧ EqOn b
    (product μ ν δ a₁ a₂ a₃ a₄ ∘ pair θ z₀) B)

lemma propagate (h : Polar.Branch B θ) (hb : AnalyticOnNhd ℝ b B) (hc : IsPreconnected B)
    (hx : x ∈ B) (hf : AnalyticAt ℝ F (pair θ z₀ x)) (he : b =ᶠ[𝓝 x] F ∘ pair θ z₀)
    (hg : ∀ z, AnalyticAt ℝ C z) (hh : Bivariate.atPoint hf = Bivariate.atPoint (hg _)) :
    EqOn b (C ∘ pair θ z₀) B := by
  have hq (y) (hy : y ∈ B) : AnalyticAt ℝ (pair θ z₀) y := by
    apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact (h.ana _ hy).contDiffAt
    exact (z_analytic y).contDiffAt
  apply hb.eqOn_of_preconnected_of_eventuallyEq (fun _ hy => (hg _).comp (hq _ hy)) hc hx
  exact he.trans ((hq _ hx).continuousAt.eventually ((Bivariate.eq_iff hf (hg _)).mp hh))

theorem SplitDrift.normal (h : SplitDrift B b μ ν η ε) (hb : Patch B b) (hg : Polar.Branch B θ)
    (hc : IsPreconnected B) (hx : x ∈ B) : Form B b θ μ ν η ε := by
  obtain ⟨F,hf,he⟩ := hb.profile hg hx
  have hv := equations hg hx h hf he
  by_cases hn : μ ≠ 0 ∨ ν ≠ 0
  · obtain ⟨δ,a,b₁,c,d,h₁,h₂,hh⟩ := hv.product hn
    exact Or.inr ⟨hn,δ,a,b₁,c,d,h₁,h₂,propagate hg hb.second hc hx hf he
      (product_analytic μ ν δ a b₁ c d) hh⟩
  push Not at hn
  obtain ⟨rfl,rfl⟩ := hn
  obtain ⟨a,b₁,c,d,hh⟩ := hv.quadratic
  exact Or.inl ⟨rfl,rfl,a,b₁,c,d,propagate hg hb.second hc hx hf he
    (quadratic_analytic η ε a b₁ c d) hh⟩

end Circular
end Transnormal
end Heat.Flows
