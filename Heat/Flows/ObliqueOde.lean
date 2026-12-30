module

public import Heat.Flows.ObliqueAcceleration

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

structure Ode (N : Relations) (s : ℝ) : Prop where
  smooth : N.smooth s
  leading : N.p s ≠ 0
  slope : deriv N.p s ≠ 0
  angular : N.m s = deriv N.p s
  normal : 2 * N.n s = deriv N.t s
  drive : N.t s * deriv N.p s - N.p s * deriv N.t s = 2 * N.p s ^ 2 * N.l s
  quadratic : deriv N.p s ^ 2 = 2 * N.p s * deriv (deriv N.p) s
  axial : deriv N.p s * N.l s = 2 * N.p s * deriv N.l s

lemma Active.offset (h : Active B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    N.offset (b x) = -2 * N.p (b x) * N.l (b x) := by
  rw [Relations.offset,h.normal_rate hg hx]; ring

lemma Active.offset_derivative (h : Active B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    deriv N.offset (b x) = -2 * deriv N.p (b x) * N.l (b x) -
      2 * N.p (b x) * deriv N.l (b x) := by
  have he : N.offset =ᶠ[𝓝 (b x)] (fun t => -2 * N.p t * N.l t) :=
    (h.openLabel hx).recover (fun t => N.offset t = -2 * N.p t * N.l t)
      ((h.dom.eventually_mem hx).mono fun _ hy => h.offset hg hy)
  have hp := (h.smooth _ hx).1.differentiableAt.hasDerivAt
  have hl := (h.smooth _ hx).2.2.2.2.differentiableAt.hasDerivAt
  rw [he.deriv_eq]
  exact ((hp.const_mul (-2)).mul hl).deriv.trans (by ring)

lemma Active.ode (h : Active B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) : Ode N (b x) := by
  have hp := h.leading _ hx
  have hq := h.leading_ode hg hx
  have hd : N.t (b x) * deriv N.p (b x) - N.p (b x) * deriv N.t (b x) =
      2 * N.p (b x) ^ 2 * N.l (b x) := by
    have he := (h.coefficients hg hx).2.1
    unfold Relations.a₁ at he
    rw [h.rate hg hx] at he
    linear_combination he - N.p (b x) * h.normal_rate hg hx
  refine ⟨h.smooth _ hx,hp,h.rate_nonzero hg hx,h.rate hg hx,h.normal_rate hg hx,hd,hq,?_⟩
  have hh := (h.second_coefficients hg hx).2.1
  unfold Relations.b₁ at hh
  rw [h.offset hg hx,h.offset_derivative hg hx] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  linear_combination (-hh + deriv N.p (b x) * hd + N.t (b x) * hq)/2

end Oblique
end Circular
end Transnormal
end Heat.Flows
