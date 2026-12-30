module

public import Heat.Flows.ObliqueTime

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

lemma Active.parameters (h : Active B b N) (hg : Polar.Branch B θ)
    (hu : Snapshot.System B I r b u) (hc : IsConnected B) :
    ∃ α : ℝ, 0 < α ∧ Model B (N.shift ∘ b) α 1 0 := by
  obtain ⟨α,k,l,hm⟩ := h.model hg hc
  have hs := h.ode_range hg
  have ht : AnalyticOnNhd ℝ N.shift (b '' B) := fun _ hy => (hs _ hy).shift_analytic
  have hp : ∀ t ∈ b '' B, 0 < deriv N.shift t := fun _ hy =>
    (hs _ hy).shift_deriv.deriv.symm ▸ zero_lt_one
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨rfl,rfl⟩ := hm.constants (system_label h.toPatch hu ht hp) hx
  refine ⟨α,?_,hm⟩
  have he := (hm.laws _ hx).1
  simp only [canonical,neg_mul,one_mul,mul_zero,zero_mul,sub_zero] at he
  have hn := sq_pos_of_ne_zero (hm.label _ hx)
  have hq : 0 ≤ angularSq (N.shift ∘ b) x := by
    obtain ⟨F,hf,hv⟩ := hm.local_chart hg hx
    rw [angular_eq hg hx hf.analytic hv]
    exact sq_nonneg _
  have hv : 0 ≤ verticalSq (N.shift ∘ b) x := sq_nonneg _
  by_contra! ha
  have hl := mul_nonpos_of_nonpos_of_nonneg ha (mul_nonneg hn.le hv)
  linarith only [he,hn,hq,hl]

end Oblique
end Circular
end Transnormal
end Heat.Flows
