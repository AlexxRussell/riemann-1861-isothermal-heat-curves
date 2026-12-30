module

public import Heat.Flows.ObliqueIntegrate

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

structure Model (B : Set Point) (b : Scalar) (α k l : ℝ) : Prop
    extends Active B b (canonical α k l) where
  scale : α ≠ 0
  label : ∀ y ∈ B, b y ≠ 0

lemma Model.restrict (h : Model B b α k l) (ho : IsOpen U) (hs : U ⊆ B) : Model U b α k l :=
  ⟨h.shrink ho hs,h.scale,fun _ hy => h.label _ (hs hy)⟩

lemma Active.model (h : Active B b N) (hg : Polar.Branch B θ) (hc : IsConnected B) :
    ∃ α k l : ℝ, Model B (N.shift ∘ b) α k l := by
  obtain ⟨α,k,l,ha,he⟩ := h.integrate hg hc
  have hu := h.ode_range hg
  have hs : AnalyticOnNhd ℝ N.shift (b '' B) := fun _ hy => (hu _ hy).shift_analytic
  have hp : ∀ s ∈ b '' B, 0 < deriv N.shift s := by
    intro t ht
    rw [(hu t ht).shift_deriv.deriv]
    norm_num
  have hn (y) (hy : y ∈ B) := (h.ode hg hy).shift_ne
  refine ⟨α,k,l,⟨⟨⟨⟨(h.change hs hp).1,h.positive⟩,fun _ _ => canonical_smooth _ _ _ _,
    ?_,?_⟩,?_,?_⟩,ha,hn⟩⟩
  · exact fun _ hy => mul_ne_zero (mul_ne_zero two_ne_zero ha) (hn _ hy)
  · intro y hy
    obtain ⟨h₁,h₂,h₃⟩ := he _ (mem_image_of_mem b hy)
    exact h.shifted_laws hg hy h₁ h₂ h₃
  · exact fun _ hy => mul_ne_zero ha (pow_ne_zero 2 (hn _ hy))
  · intro y hy
    have hd := h.ode hg hy
    rw [vertical_comp (h.second _ hy) hd.shift_analytic,hd.shift_deriv.deriv,one_pow,one_mul]
    exact h.height _ hy

end Oblique
end Circular
end Transnormal
end Heat.Flows
