module

public import Heat.Flows.ShearContinueTangent

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable {F G : ℝ → ℝ} {J : Set ℝ} {t k : ℝ}

variable {δ d l : ℝ} {C D : ℝ → ℝ}

variable (h : Directed B r s A W V a b)
include h

/-- Scalar analytic continuation across all possible zeros of the
component of the translation along the first coordinate. -/
theorem law (hc : IsPreconnected B) (he : ∀ y ∈ B, Identity r a k y) :
    ∃ C : ℝ → ℝ, AnalyticOnNhd ℝ C (r '' B) ∧
      ∀ t ∈ r '' B, deriv a t = a t * C t - k := by
  obtain ⟨C,hC,hf⟩ := Fiber.Envelope.factor_scalar h.dom hc h.first
    (fun _ => h.first_ne) (fun _ => h.ana_coefficient k) (h.tangent_zero hc he)
  refine ⟨C,hC,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [← hf _ hx,h.profile he hx,add_sub_cancel_right]

end Directed
end Spatial
end Moving
end Heat.Flows
