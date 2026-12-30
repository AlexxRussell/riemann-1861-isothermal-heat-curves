module

public import Heat.Flows.ObliqueActive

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

/-- Half of the difference between the angular derivative of the squared
vertical speed and twice the vertical acceleration times angular speed. -/
def current (N : Relations) (F : Labels → ℝ) (q : Labels) :=
  step e₂ F q * step e₁ (step e₂ F) q - N.l (F q) * step e₁ F q

lemma Local.current_analytic (h : Local N F p) : AnalyticAt ℝ (current N F) p :=
  let hY := step_analytic h.analytic e₂
  (hY.mul (step_analytic hY e₁)).sub ((h.smooth.2.2.2.2.comp h.analytic).mul
    (step_analytic h.analytic e₁))

lemma Local.current_constant (h : Local N F p) : step e₂ (current N F) p = 0 := by
  have hf := h.analytic
  have hl := h.smooth.2.2.2.2
  have hx := step_analytic hf e₁
  have hy := step_analytic hf e₂
  have hj := step_analytic hy e₁
  have he : step e₂ (step e₂ F) =ᶠ[𝓝 p] fun z => N.l (F z) :=
    h.eqs.mono fun _ hz => hz.height
  have hc : AnalyticAt ℝ (fun z => N.l (F z)) p := hl.comp hf
  have h₁ : AnalyticAt ℝ (fun z => step e₂ F z * step e₁ (step e₂ F) z) p := hy.mul hj
  have h₂ : AnalyticAt ℝ (fun z => N.l (F z) * step e₁ F z) p := hc.mul hx
  unfold current
  rw [step_sub e₂ h₁ h₂,step_mul e₂ hy hj,step_mul e₂ hc hx,mixed hy,mixed hf,
    step_eq e₁ he,he.self_of_nhds,chain e₁ hl hf,chain e₂ hl hf]
  ring

def Relations.offset (N : Relations) (s : ℝ) := 2*N.n s - deriv N.t s - 2*N.p s*N.l s

lemma Relations.smooth.offset_analytic (h : N.smooth s) : AnalyticAt ℝ N.offset s := by
  obtain ⟨hp,ht,_,hn,hl⟩ := h
  exact ((analyticAt_const.mul hn).sub ht.deriv).sub ((analyticAt_const.mul hp).mul hl)

lemma Local.balance (h : Local N F p) (hm : N.m (F p) = deriv N.p (F p)) :
    2 * (N.p (F p) * current N F p) =
      step e₁ F p * (deriv N.p (F p) * step e₂ F p ^ 2 + N.offset (F p)) := by
  have ha := h.first e₁
  rw [h.eqs.self_of_nhds.angle,hm] at ha
  unfold current Relations.offset
  linear_combination -ha

end Oblique
end Circular
end Transnormal
end Heat.Flows
