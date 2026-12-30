module

public import Heat.Flows.ObliqueSliceJet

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

structure HeatJet (α k l : ℝ) (F G₀ : Labels → ℝ) (p : Labels) : Prop where
  first : AnalyticAt ℝ F p
  second : AnalyticAt ℝ G₀ p
  radius : p 0 ≠ 0
  label : p 1 ≠ 0
  leading : denom α p ≠ 0
  active : carried α F p ≠ 0
  basic : step e₂ (carried α F) p = 0
  next : step e₂ (carried α G₀) p = 0
  law : denom α p * residual F G₀ p = source α k l p * step e₂ F p

lemma Model.heat (h : Model B b α k l) (hu : Snapshot.System B I r b u)
    (hn : ∀ y ∈ B, denom α (pair r b y) ≠ 0) (hx : x ∈ B) :
    ∃ F G₀ : Labels → ℝ, ∀ᶠ p in 𝓝 (pair r b x), HeatJet α k l F G₀ p := by
  have hr := (h.positive _ hx).ne'
  have hb := h.label _ hx
  have hs := hn _ hx
  have hp : gradient r x ≠ 0 := by
    intro he
    have hw := h.unit x hx
    rw [he,zero_dotProduct] at hw
    exact zero_ne_one hw
  obtain ⟨t,ht,h₀⟩ : ∃ t ∈ I, ¬∃ s : ℝ, gradient (u t) x = s • gradient r x := by
    by_contra! hh
    exact no_span_line hp hh (hu.spans _ hx)
  obtain ⟨J,hj⟩ := (h.line hn).jets hu.time hu.heat hu.basic hx ht
  obtain ⟨hf,hf',he,hw⟩ := hj 0
  obtain ⟨hg,_,hh,_⟩ := hj 1
  have ht' : step e₂ (J 0) (pair r b x) ≠ 0 := by
    intro hz
    apply h₀
    refine ⟨step e₁ (J 0) (pair r b x),?_⟩
    change u t =ᶠ[𝓝 x] J 0 ∘ pair r b at hf'
    rw [grad_congr hf',grad_chain (h.first _ hx).differentiableAt (h.second _ hx).differentiableAt
      hf.differentiableAt]
    unfold step at *
    rw [hz,zero_smul,add_zero]
  refine ⟨J 0,J 1,?_⟩
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt,
    (coord 0 (pair r b x)).continuousAt.eventually_ne hr,
    (coord 1 (pair r b x)).continuousAt.eventually_ne hb,
    (denom_analytic α _).continuousAt.eventually_ne hs,
    (step_analytic hf e₂).continuousAt.eventually_ne ht',he,hh,hw]
    with q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨h₁,h₂,h₃,h₄,h₅,mul_ne_zero h₅ h₆,carried_flat h₁ h₅ h₇,carried_flat h₂ h₅ h₈,
    carried_reduce h₁ h₅ h₃ h₉⟩

end Oblique
end Circular
end Transnormal
end Heat.Flows
