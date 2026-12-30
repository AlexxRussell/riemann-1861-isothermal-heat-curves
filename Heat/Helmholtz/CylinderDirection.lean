module

public import Heat.Helmholtz.CylinderUniqueness

@[expose] public section

/-! A fixed rank-one Hessian on one graph patch determines a parallel relation on the entire domain. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


open Bivariate
variable {B : Set Point} {x : Point} {a b c : Scalar} {μ ν σ k d : ℝ}

def FixedAt (a b c : Scalar) (k : ℝ) (x : Point) :=
  regular a b x ∧ ∃ F : Labels → ℝ,
    AnalyticAt ℝ F (pair a b x) ∧ c =ᶠ[𝓝 x] F ∘ pair a b ∧
    normal F (pair a b x) 0 ≠ 0 ∧
    ∀ᶠ q in 𝓝 (pair a b x), normal F q = normal F q 0 • ![1,2*k,k^2]

lemma of_fixed (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hx : x ∈ B) (hr : FixedAt a b c k x) :
    ∃! d, Coefficient B a b c k d := by
  have ha := Reg.eigen_analytic ho h.first
  have hb := Reg.eigen_analytic ho h.second
  have hw := Reg.eigen_analytic ho h.third
  obtain ⟨hr,F,hF,hf,_,he⟩ := hr
  have hh : Fiber.Envelope.Ruled (scalar _ k) (Bivariate.atPoint hF) := by
    constructor
    · apply Subtype.ext
      apply Germ.coe_eq.mpr
      filter_upwards [he,hF.eventually_analyticAt] with q hq hf
      change step e₁ (step e₂ F) q = k * step e₁ (step e₁ F) q
      rw [normal_steps hf] at hq
      have hm : 2*step e₁ (step e₂ F) q = step e₁ (step e₁ F) q * (2*k) := congrFun hq 1
      linear_combination hm/2
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [he,hF.eventually_analyticAt] with q hq hf
    change step e₂ (step e₂ F) q = k * step e₁ (step e₂ F) q
    rw [normal_steps hf] at hq
    have hm : 2*step e₁ (step e₂ F) q = step e₁ (step e₁ F) q * (2*k) := congrFun hq 1
    have hn : step e₂ (step e₂ F) q = step e₁ (step e₁ F) q * k^2 := congrFun hq 2
    linear_combination hn - k*hm/2
  obtain ⟨d,G,hG,hg⟩ := (Fiber.Envelope.parallel_iff hF k).mp hh
  have hd : Coefficient B a b c k d := by
    apply Fiber.Envelope.local_coefficient ho hc hx ha hb hw
    refine ⟨G,hG,?_⟩
    filter_upwards [hf,(Null.ana_pair (ha _ hx) (hb _ hx)).continuousAt.eventually hg]
      with y hy hy'
    have h₀ : c y = d*b y + G (shear a b k y) := hy.trans hy'
    change c y + (-d)*b y = G (shear a b k y)
    rw [h₀]
    ring
  exact ⟨d,hd,fun e he =>
    Fiber.Envelope.coefficient_unique hx (ha _ hx) (hb _ hx) (hw _ hx) hr he hd⟩

end Heat.Helmholtz.Cylinder
