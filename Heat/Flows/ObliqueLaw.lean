module

public import Heat.Flows.ObliqueResidual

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

variable {N : Relations}

local notation "z₀" => Heat.Weighted.Z
variable {G₀ : Labels → ℝ} {v q : Labels}

def NearHeat (α k l : ℝ) (F G₀ : Labels → ℝ) (p : Labels) :=
  ∀ᶠ q in 𝓝 p, HeatJet α k l F G₀ q

lemma NearHeat.at_point (h : NearHeat α k l F G₀ p) : HeatJet α k l F G₀ p :=
  h.self_of_nhds

lemma NearHeat.near (h : NearHeat α k l F G₀ p) : ∀ᶠ q in 𝓝 p, NearHeat α k l F G₀ q :=
  eventually_eventually_nhds.mpr h

lemma NearHeat.law_derivative (h : NearHeat α k l F G₀ p) :
    denom α p * step e₂ (residual F G₀) p + 2*α*p 1*residual F G₀ p =
      source α k l p * step e₂ (step e₂ F) p +
      gain k l p * (3*α*p 1 ^ 2 - p 0 ^ 2) * step e₂ F p := by
  have ha := h.at_point.first
  have hb := h.at_point.second
  have he : (fun q => denom α q * residual F G₀ q) =ᶠ[𝓝 p]
      (fun q => source α k l q * step e₂ F q) := h.mono fun _ hh => hh.law
  have hh := step_eq e₂ he
  rw [step_mul e₂ (denom_analytic α p) (residual_analytic ha hb),
    step_mul e₂ (source_analytic α k l p) (step_analytic ha e₂),denom_step,source_height] at hh
  simp only [e₂,cons_val] at hh ⊢
  linear_combination hh

end Oblique
end Circular
end Transnormal
end Heat.Flows
