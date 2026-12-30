module

public import Heat.Flows.ObliqueEliminate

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

structure Frozen (F : Labels → ℝ) (p : Labels) : Prop where
  analytic : AnalyticAt ℝ F p
  near_zero : ∀ᶠ q in 𝓝 p, step e₂ F q = 0

lemma Frozen.near (h : Frozen F p) : ∀ᶠ q in 𝓝 p, Frozen F q := by
  filter_upwards [h.analytic.eventually_analyticAt,eventually_eventually_nhds.mpr h.near_zero]
    with q ha hb
  exact ⟨ha,hb⟩

lemma Frozen.eq (h : Frozen F p) : step e₂ F p = 0 := h.near_zero.self_of_nhds

lemma Frozen.radial (h : Frozen F p) : Frozen (step e₁ F) p := by
  refine ⟨step_analytic h.analytic _,?_⟩
  filter_upwards [h.near] with q hq
  have he : step e₂ F =ᶠ[𝓝 q] (fun _ => 0) := hq.near_zero
  rw [mixed hq.analytic,step_eq e₁ he,step_constant]

lemma Frozen.mul (hf : Frozen F p) (hg : Frozen G₀ p) :
    Frozen (fun q => F q * G₀ q) p := by
  refine ⟨hf.analytic.mul hg.analytic,?_⟩
  filter_upwards [hf.near,hg.near] with q hu hv
  rw [step_mul e₂ hu.analytic hv.analytic,hu.eq,hv.eq,mul_zero,mul_zero,add_zero]

lemma Frozen.add (hf : Frozen F p) (hg : Frozen G₀ p) :
    Frozen (fun q => F q + G₀ q) p := by
  refine ⟨hf.analytic.add hg.analytic,?_⟩
  filter_upwards [hf.near,hg.near] with q hu hv
  rw [step_add e₂ hu.analytic hv.analytic,hu.eq,hv.eq,add_zero]

lemma Frozen.sub (hf : Frozen F p) (hg : Frozen G₀ p) :
    Frozen (fun q => F q - G₀ q) p := by
  refine ⟨hf.analytic.sub hg.analytic,?_⟩
  filter_upwards [hf.near,hg.near] with q hu hv
  rw [step_sub e₂ hu.analytic hv.analytic,hu.eq,hv.eq,sub_zero]

lemma Frozen.num (s : ℝ) : Frozen (fun _ => s) p :=
  ⟨analyticAt_const,Eventually.of_forall fun _ => step_constant _ _ _⟩

lemma Frozen.radius (p : Labels) : Frozen (fun q : Labels => q 0) p :=
  ⟨coord 0 p,Eventually.of_forall fun _ => step_pick e₂ 0⟩

lemma Frozen.sq (hf : Frozen F p) : Frozen (fun q => F q ^ 2) p := by
  simpa only [pow_two] using hf.mul hf

end Oblique
end Circular
end Transnormal
end Heat.Flows
