module

public import Heat.Flows.ShearContinueCoefficient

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

lemma law_of_lap (hc : IsPreconnected B) (hu : IsOpen U) (hs : U ⊆ B) (hx : x ∈ U)
    (H : Clock a F (r '' U))
    (he : ∀ y ∈ U, laplacian (F ∘ r) y = k * (speed (F ∘ r) y - 1)) :
    ∃ C : ℝ → ℝ, AnalyticOnNhd ℝ C (r '' B) ∧
      ∀ t ∈ r '' B, deriv a t = a t * C t - k := by
  have ho : IsOpen (r '' U) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact (Fiber.Envelope.open_label (h.first _ (hs hy)) (h.first_ne (hs hy))).recover
      (fun v => v ∈ r '' U) ((hu.eventually_mem hy).mono fun _ hz => mem_image_of_mem _ hz)
  apply h.law hc
  exact h.identity hc hu hs hx fun _ hy =>
    transport_identity (h.first _ (hs hy)) ho hy (h.left _ (mem_image_of_mem _ (hs hy))) H
      (he _ hy)

end Directed
end Spatial
end Moving
end Heat.Flows
