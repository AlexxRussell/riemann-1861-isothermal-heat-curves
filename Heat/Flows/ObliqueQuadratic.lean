module

public import Heat.Flows.ObliqueFlat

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

variable {Z₁ : Labels → ℝ}

lemma Frozen.first_identity (hf : Frozen F p) (hg : Frozen G₀ p) (hc : Frozen C p)
    (hz : AnalyticAt ℝ Z₁ p) (hn : step e₂ Z₁ p ≠ 0)
    (he : ∀ᶠ q in 𝓝 p, F q * Z₁ q ^ 2 + G₀ q * Z₁ q + C q = 0) :
    (F p + F p) * Z₁ p + G₀ p = 0 := by
  have hh : (fun q => F q * Z₁ q ^ 2 + G₀ q * Z₁ q + C q) =ᶠ[𝓝 p] fun _ => 0 := he
  have ha : AnalyticAt ℝ (fun q => Z₁ q ^ 2) p := hz.pow 2
  have hb : AnalyticAt ℝ (fun q => F q * Z₁ q ^ 2) p := hf.analytic.mul ha
  have hd : AnalyticAt ℝ (fun q => G₀ q * Z₁ q) p := hg.analytic.mul hz
  have hk : AnalyticAt ℝ (fun q => F q * Z₁ q ^ 2 + G₀ q * Z₁ q) p := hb.add hd
  have hm := step_eq e₂ hh
  rw [step_add e₂ hk hc.analytic,step_add e₂ hb hd,step_mul e₂ hf.analytic ha,
    step_mul e₂ hg.analytic hz,square e₂ hz,hf.eq,hg.eq,hc.eq,step_constant] at hm
  apply mul_right_cancel₀ hn
  linear_combination hm

lemma Frozen.linear (hf : Frozen F p) (hg : Frozen G₀ p)
    (hz : AnalyticAt ℝ Z₁ p) (hn : step e₂ Z₁ p ≠ 0)
    (he : ∀ᶠ q in 𝓝 p, F q * Z₁ q + G₀ q = 0) : F p = 0 := by
  have hh : (fun q => F q * Z₁ q + G₀ q) =ᶠ[𝓝 p] fun _ => 0 := he
  have ha : AnalyticAt ℝ (fun q => F q * Z₁ q) p := hf.analytic.mul hz
  have hm := step_eq e₂ hh
  rw [step_add e₂ ha hg.analytic,step_mul e₂ hf.analytic hz,hf.eq,hg.eq,step_constant] at hm
  apply mul_right_cancel₀ hn
  linear_combination hm

lemma Frozen.compare (hf : Frozen F p) (hg : Frozen G₀ p) (hc : Frozen C p)
    (hz : AnalyticAt ℝ Z₁ p) (hn : step e₂ Z₁ p ≠ 0)
    (he : ∀ᶠ q in 𝓝 p, F q * Z₁ q ^ 2 + G₀ q * Z₁ q + C q = 0) :
    F p = 0 ∧ G₀ p = 0 ∧ C p = 0 := by
  have hh : ∀ᶠ q in 𝓝 p, (F q + F q) * Z₁ q + G₀ q = 0 := by
    filter_upwards [hf.near,hg.near,hc.near,hz.eventually_analyticAt,
      (step_analytic hz e₂).continuousAt.eventually_ne hn,eventually_eventually_nhds.mpr he]
      with q hu hv hw ha hb hd
    exact hu.first_identity hv hw ha hb hd
  have ha : F p + F p = 0 := (hf.add hf).linear hg hz hn hh
  have hb : F p = 0 := by linarith
  have hd : G₀ p = 0 := by simpa only [ha,zero_mul,zero_add] using hh.self_of_nhds
  exact ⟨hb,hd,by simpa [hb,hd] using he.self_of_nhds⟩

end Oblique
end Circular
end Transnormal
end Heat.Flows
