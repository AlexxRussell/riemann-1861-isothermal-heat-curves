module

public import Heat.Flows.CircularTensor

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

def product (μ ν δ a b c d : ℝ) (q : Labels) :=
  δ + (evenMode μ (q 0) * (a * evenMode ν (q 1) + b * oddMode ν (q 1)) +
    oddMode μ (q 0) * (c * evenMode ν (q 1) + d * oddMode ν (q 1)))

lemma product_analytic (μ ν δ a b c d : ℝ) (q : Labels) :
    AnalyticAt ℝ (product μ ν δ a b c d) q := by
  have he (μ) (i : Fin 2) := analytic_scalar (z := q) i (even_analytic μ _)
  have ho (μ) (i : Fin 2) := analytic_scalar (z := q) i (odd_analytic μ _)
  exact analyticAt_const.add (((he μ 0).mul
    ((analyticAt_const.mul (he ν 1)).add (analyticAt_const.mul (ho ν 1)))).add
      ((ho μ 0).mul ((analyticAt_const.mul (he ν 1)).add (analyticAt_const.mul (ho ν 1)))))

lemma Equations.shift (h : Equations v μ ν η ε) (hn : μ ≠ 0 ∨ ν ≠ 0) :
    ∃ δ : ℝ, μ * δ + η = 0 ∧ ν * δ + ε = 0 := by
  have he := h.compatible
  rcases hn with hm|hm
  · exact ⟨-η/μ,by field_simp;ring,by field_simp;linear_combination -he⟩
  exact ⟨-ε/ν,by field_simp;linear_combination he,by field_simp;ring⟩

lemma Equations.product (h : Equations v μ ν η ε) (hn : μ ≠ 0 ∨ ν ≠ 0) :
    ∃ δ a b c d : ℝ, μ * δ + η = 0 ∧ ν * δ + ε = 0 ∧
      v = Bivariate.atPoint (product_analytic μ ν δ a b c d p) := by
  obtain ⟨δ,h₁,h₂⟩ := h.shift hn
  have hx : X (X (v - scalar p δ)) = scalar p μ * (v - scalar p δ) := by
    have he : scalar p μ * scalar p δ + scalar p η = 0 := by
      change scalar p (μ*δ+η) = 0
      rw [h₁]
      rfl
    have hh := h.first
    unfold X at hh
    simp [X,hh]
    linear_combination he
  have hy : Y (Y (v - scalar p δ)) = scalar p ν * (v - scalar p δ) := by
    have he : scalar p ν * scalar p δ + scalar p ε = 0 := by
      change scalar p (ν*δ+ε) = 0
      rw [h₂]
      rfl
    have hh := h.second
    unfold Y at hh
    simp [Y,hh]
    linear_combination he
  obtain ⟨a,b,c,d,he⟩ := tensor hx hy
  exact ⟨δ,a,b,c,d,h₁,h₂,sub_eq_iff_eq_add'.mp he⟩

end Circular
end Transnormal
end Heat.Flows
