module

public import Heat.Flows.CircularForm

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

lemma quadratic_jet (p : Labels) (η ε a b c d : ℝ) :
    Equations (Bivariate.atPoint (quadratic_analytic η ε a b c d p)) 0 0 η ε := by
  change Equations (particular p η ε + (scalar p a + scalar p b * label p 1 +
    label p 0 * (scalar p c + scalar p d * label p 1))) 0 0 η ε
  constructor <;> simp [particular,X,Y,halves,show scalar p 0 = 0 from rfl]

lemma product_jet (p : Labels) (a b c d : ℝ) {δ : ℝ} (hx : μ*δ+η = 0) (hy : ν*δ+ε = 0) :
    Equations (Bivariate.atPoint (product_analytic μ ν δ a b c d p)) μ ν η ε := by
  change Equations (scalar p δ + (ev p μ 0 * (scalar p a * ev p ν 1 + scalar p b * od p ν 1) +
    od p μ 0 * (scalar p c * ev p ν 1 + scalar p d * od p ν 1))) μ ν η ε
  constructor
  · have he : scalar p μ * scalar p δ + scalar p η = 0 := by
      change scalar p (μ*δ+η) = 0
      rw [hx]
      rfl
    simp [X]
    linear_combination -he
  have he : scalar p ν * scalar p δ + scalar p ε = 0 := by
    change scalar p (ν*δ+ε) = 0
    rw [hy]
    rfl
  simp [Y]
  linear_combination -he

lemma equation_of_germ (h : Polar.Branch B θ) (hx : x ∈ B)
    (hf : AnalyticAt ℝ F (pair θ z₀ x)) (he : b =ᶠ[𝓝 x] F ∘ pair θ z₀)
    (hs : Equations (Bivariate.atPoint hf) μ ν η ε) :
    circle b x = μ * b x + η ∧ axial b x = ν * b x + ε := by
  rw [angular_law h hx hf he,vertical_law h hx hf he,he.self_of_nhds]
  exact ⟨((Bivariate.eq_iff (step_analytic (step_analytic hf e₁) e₁)
      (((analyticAt_const (v := μ)).mul hf).add (analyticAt_const (v := η)))).mp hs.first).self_of_nhds,
    ((Bivariate.eq_iff (step_analytic (step_analytic hf e₂) e₂)
      (((analyticAt_const (v := ν)).mul hf).add (analyticAt_const (v := ε)))).mp hs.second).self_of_nhds⟩

lemma Form.split (hf : Form B b θ μ ν η ε) (hg : Polar.Branch B θ) :
    SplitDrift B b μ ν η ε := by
  have he (x) (hx : x ∈ B) : circle b x = μ * b x + η ∧ axial b x = ν * b x + ε := by
    rcases hf with ⟨rfl,rfl,a,b₁,c,d,h⟩|⟨_,δ,a,b₁,c,d,h₁,h₂,h⟩
    · exact equation_of_germ hg hx (quadratic_analytic _ _ _ _ _ _ _)
        (h.eventuallyEq_of_mem (hg.dom.mem_nhds hx)) (quadratic_jet _ _ _ _ _ _ _)
    exact equation_of_germ hg hx (product_analytic _ _ _ _ _ _ _ _)
      (h.eventuallyEq_of_mem (hg.dom.mem_nhds hx)) (product_jet _ _ _ _ _ h₁ h₂)
  exact ⟨fun _ hx => (he _ hx).1,fun _ hx => (he _ hx).2⟩

end Circular
end Transnormal
end Heat.Flows
