module

public import Heat.Flows.ObliqueDerivative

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

def Relations.a₂ (N : Relations) (s : ℝ) := 2 * N.p s * (N.m s - deriv N.p s)
def Relations.a₁ (N : Relations) (s : ℝ) :=
  2 * N.p s * N.n s + 2 * N.m s * N.t s - deriv N.p s * N.t s -
  2 * N.p s * deriv N.t s - 2 * N.p s ^ 2 * N.l s
def Relations.a₀ (N : Relations) (s : ℝ) := N.t s * (2*N.n s - deriv N.t s)

lemma Local.polynomial (h : Local N F p) :
    N.a₂ (F p) * (step e₂ F p ^ 2) ^ 2 + N.a₁ (F p) * step e₂ F p ^ 2 + N.a₀ (F p) = 0 := by
  have ha := h.first e₁
  have hb := h.first e₂
  have hs := h.eqs.self_of_nhds
  rw [hs.angle] at ha
  rw [mixed h.analytic,hs.height] at hb
  unfold Relations.a₂ Relations.a₁ Relations.a₀
  linear_combination step e₁ F p * ha + N.p (F p)*step e₂ F p * hb -
    ((2*N.m (F p) - deriv N.p (F p))*step e₂ F p ^ 2 + 2*N.n (F p)-deriv N.t (F p)) * hs.squared

lemma Region.extract (h : Region B b N) (hg : Polar.Branch B θ) (hx : x ∈ B)
    (hf : Local N F (pair θ z₀ x)) (he : b =ᶠ[𝓝 x] F ∘ pair θ z₀)
    (ht : ∀ᶠ p in 𝓝 (pair θ z₀ x), P (F p) * (step e₂ F p ^ 2) ^ 2 +
      Q (F p) * step e₂ F p ^ 2 + T (F p) = 0) :
    P (b x) = 0 ∧ Q (b x) = 0 ∧ T (b x) = 0 := by
  have hc := pair_continuous (hg.ana _ hx).continuousAt (z_analytic x).continuousAt
  apply h.compare hx
  filter_upwards [h.dom.mem_nhds hx,hc.eventually ht,hc.eventually hf.analytic.eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with y hy hv hk hh hb
  rw [vertical_eq hg hy hk hh,← hb,hh.self_of_nhds]
  exact hv

lemma Region.coefficients (h : Region B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    N.a₂ (b x) = 0 ∧ N.a₁ (b x) = 0 ∧ N.a₀ (b x) = 0 := by
  obtain ⟨F,hf,he⟩ := h.local_chart hg hx
  exact h.extract hg hx hf he (hf.near.mono fun _ hz => hz.polynomial)

end Oblique
end Circular
end Transnormal
end Heat.Flows
