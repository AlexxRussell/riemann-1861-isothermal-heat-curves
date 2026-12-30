module

public import Heat.Flows.ShearActionSeparate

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

open Transnormal
namespace Projects
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}

variable (h : LineChart B r s A vertical W V)
    (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
include h ho

theorem generators (hc : IsPreconnected B) (hv : Projects B r s v) :
    ∃ a b : ℝ → ℝ, AnalyticOnNhd ℝ a (r '' B) ∧ AnalyticOnNhd ℝ b (s '' B) ∧
      (∀ y ∈ B, D v r y = a (r y)) ∧ ∀ y ∈ B, D v s y = b (s y) := by
  obtain ⟨a,ha,he⟩ := Fiber.Envelope.factor_scalar h.dom hc h.first
    (fun _ hx => Vertical.first_ne h hx) (fun _ hx => anaD (h.first _ hx) v)
    (fun _ hx => (separate h ho hv hx).1)
  obtain ⟨b,hb,hf⟩ := Fiber.Envelope.factor_scalar h.dom hc h.second
    (fun _ hx => Vertical.second_ne h hx) (fun _ hx => anaD (h.second _ hx) v)
    (fun _ hx => (separate h ho hv hx).2)
  exact ⟨a,b,ha,hb,he,hf⟩

end Projects
end Spatial
end Moving
end Heat.Flows
