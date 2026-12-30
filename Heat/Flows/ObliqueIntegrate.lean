module

public import Heat.Flows.ObliqueCanonical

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

lemma Active.ode_range (h : Active B b N) (hg : Polar.Branch B θ) :
    ∀ s ∈ b '' B, Ode N s := by
  rintro _ ⟨y,hy,rfl⟩
  exact h.ode hg hy

lemma Active.shift_second (h : Active B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    deriv (deriv N.shift) (b x) = 0 := by
  have he : deriv N.shift =ᶠ[𝓝 (b x)] fun _ => 1 :=
    (h.openLabel hx).recover (fun t => deriv N.shift t = 1)
      ((h.dom.eventually_mem hx).mono fun _ hy => (h.ode hg hy).shift_deriv.deriv)
  rw [he.deriv_eq]
  simp

lemma Active.integrate (h : Active B b N) (hg : Polar.Branch B θ) (hc : IsConnected B) :
    ∃ α k l : ℝ, α ≠ 0 ∧ ∀ s ∈ b '' B,
      N.scale s = α ∧ N.ratio s = l ∧ -α * N.energy s = k := by
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨ho,hp⟩ := h.toFrame.range hc.isPreconnected
  have hs := mem_image_of_mem b hx
  have hd := h.ode hg hx
  have hn : N.scale (b x) ≠ 0 := div_ne_zero hd.leading (pow_ne_zero 2 hd.shift_ne)
  refine ⟨N.scale (b x),-N.scale (b x)*N.energy (b x),N.ratio (b x),hn,?_⟩
  intro t ht
  have hu := h.ode_range hg
  exact ⟨constant_on_interval ho hp (fun _ hy => (hu _ hy).scale_deriv) _ ht _ hs,
    constant_on_interval ho hp (fun _ hy => (hu _ hy).ratio_deriv) _ ht _ hs,
    congrArg (fun z => -N.scale (b x)*z)
      (constant_on_interval ho hp (fun _ hy => (hu _ hy).energy_deriv) _ ht _ hs)⟩

lemma Active.shifted_laws (h : Active B b N) (hg : Polar.Branch B θ) (hx : x ∈ B)
    (ha : N.scale (b x) = α) (hl : N.ratio (b x) = l) (he : -α * N.energy (b x) = k) :
    (canonical α k l).laws (N.shift ∘ b) x := by
  have hd := h.ode hg hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hd.evaluate ha hl he
  obtain ⟨hp,hm,hb⟩ := h.laws _ hx
  have hu := h.second _ hx
  have hv := hd.shift_analytic
  simp only [Relations.laws,angular_comp hu hv,circle_comp hu hv,vertical_comp hu hv,
    axial_comp hu hv,h.shift_second hg hx,hd.shift_deriv.deriv,hp,hm,hb,h₁,h₂,h₃,h₄,h₅,
    canonical,Function.comp_apply,one_pow,one_mul,zero_mul,zero_add,and_self]

end Oblique
end Circular
end Transnormal
end Heat.Flows
