module

public import Heat.Flows.ObliqueModel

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

def denom (α : ℝ) (q : Labels) := q 0 ^ 2 + α * q 1 ^ 2
def speed (α : ℝ) (q : Labels) := 2 * α * q 1 / denom α q
def forcing (α k l : ℝ) (q : Labels) :=
  q 1 * (k - l * q 0 ^ 2) * (α * q 1 ^ 2 - q 0 ^ 2) / (q 0 ^ 2 * denom α q)

lemma coord (i : Fin 2) (p : Labels) : AnalyticAt ℝ (fun q : Labels => q i) p :=
  pick_analytic i p

lemma denom_analytic (α : ℝ) (p : Labels) : AnalyticAt ℝ (denom α) p :=
  ((coord 0 p).pow 2).add (analyticAt_const.mul ((coord 1 p).pow 2))

lemma denom_step (α : ℝ) (v p : Labels) :
    step v (denom α) p = 2 * p 0 * v 0 + 2 * α * p 1 * v 1 := by
  have hc : AnalyticAt ℝ (fun _ : Labels => α) p := analyticAt_const
  have hs : AnalyticAt ℝ (fun q : Labels => α * q 1 ^ 2) p := hc.mul ((coord 1 p).pow 2)
  have hz : step v (fun _ => α) p = 0 := by simp [step]
  unfold denom
  rw [step_add v (show AnalyticAt ℝ (fun q : Labels => q 0 ^ 2) p from (coord 0 p).pow 2) hs,
    step_mul v hc (show AnalyticAt ℝ (fun q : Labels => q 1 ^ 2) p from (coord 1 p).pow 2),
    square v (coord 0 p),square v (coord 1 p),step_pick,step_pick,hz]
  ring

lemma Model.regular_radius (h : Model B b α k l) (hx : x ∈ B) :
    ∃ y ∈ B, denom α (pair r b y) ≠ 0 := by
  by_contra! he
  have hh : denom α =ᶠ[𝓝 (pair r b x)] 0 :=
    recover_identity (P := fun q => denom α q = 0) (h.first _ hx) (h.second _ hx) (h.reg _ hx)
      ((h.dom.eventually_mem hx).mono he)
  have hz := step_eq e₁ hh
  rw [denom_step] at hz
  have hp := h.positive _ hx
  simp [step,pair,e₁,hp.ne'] at hz

end Oblique
end Circular
end Transnormal
end Heat.Flows
