module

public import Heat.Flows.ObliqueFlux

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

def Relations.b₂ (N : Relations) (s : ℝ) :=
  N.p s * (deriv N.p s ^ 2 - 2 * N.p s * deriv (deriv N.p) s)

def Relations.b₁ (N : Relations) (s : ℝ) :=
  2*deriv N.p s*N.p s*N.offset s + 2*deriv N.p s^2*N.t s -
    N.p s*deriv N.p s*(N.offset s+2*N.p s*N.l s+deriv N.t s) -
    2*N.p s^2*(2*deriv N.p s*N.l s+deriv N.offset s) -
    2*N.p s*N.t s*deriv (deriv N.p) s

def Relations.b₀ (N : Relations) (s : ℝ) :=
  2*deriv N.p s*N.t s*N.offset s - N.p s*(2*N.p s*N.l s+deriv N.t s)*N.offset s -
    2*N.p s*N.t s*(2*deriv N.p s*N.l s+deriv N.offset s)

set_option maxHeartbeats 900000 in
lemma Local.second (h : Local N F p) (hm : N.m =ᶠ[𝓝 (F p)] deriv N.p)
    (hy : step e₂ F p ≠ 0) :
    N.b₂ (F p) * (step e₂ F p ^ 2) ^ 2 + N.b₁ (F p) * step e₂ F p ^ 2 + N.b₀ (F p) = 0 := by
  have ha := h.balance hm.self_of_nhds
  have hb := h.balance_derivative hm
  have hd := h.first e₂
  rw [mixed h.analytic,h.eqs.self_of_nhds.height] at hd
  apply mul_left_cancel₀ hy
  unfold Relations.b₂ Relations.b₁ Relations.b₀
  unfold flux at hb
  linear_combination
    2*N.p (F p)*step e₁ F p * hb -
    2*step e₁ F p*deriv N.p (F p)*step e₂ F p * ha +
    N.p (F p)*(deriv N.p (F p)*step e₂ F p ^ 2 + N.offset (F p)) * hd -
    (2*deriv N.p (F p)*(deriv N.p (F p)*step e₂ F p ^ 2 + N.offset (F p)) -
      2*N.p (F p)*(deriv (deriv N.p) (F p)*step e₂ F p ^ 2 +
        2*deriv N.p (F p)*N.l (F p) + deriv N.offset (F p))) * step e₂ F p *
      h.eqs.self_of_nhds.squared

lemma Active.second_coefficients (h : Active B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    N.b₂ (b x) = 0 ∧ N.b₁ (b x) = 0 ∧ N.b₀ (b x) = 0 := by
  obtain ⟨F,hf,he⟩ := h.local_chart hg hx
  have hy := h.height _ hx
  rw [vertical_eq hg hx hf.analytic he] at hy
  have hn : step e₂ F (pair θ z₀ x) ≠ 0 := fun hh => hy (by simp [hh])
  have hm := h.rate_near hg hx
  rw [show b x = F (pair θ z₀ x) from he.self_of_nhds] at hm
  apply h.extract hg hx hf he
  filter_upwards [hf.near,(step_analytic hf.analytic e₂).continuousAt.eventually_ne hn,
    hf.analytic.continuousAt.eventually (eventually_eventually_nhds.mpr hm)] with q hq hv hh
  exact hq.second hh hv

end Oblique
end Circular
end Transnormal
end Heat.Flows
