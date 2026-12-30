module

public import Heat.Flows.ShearGaugeActive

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

variable (h : Directed B r s A W V a b)
include h

lemma clocks (hc : IsPreconnected B)
    (ha : ∀ x ∈ B, a (r x) ≠ 0) (hb : ∀ x ∈ B, b (s x) ≠ 0) :
    ∃ F G : ℝ → ℝ, Clock a F (r '' B) ∧ Clock b G (s '' B) := by
  obtain ⟨x,hx,_⟩ := h.active
  obtain ⟨ho,ht⟩ := interval h.dom hc h.first (fun _ => h.first_ne)
  obtain ⟨hu,hv⟩ := interval h.dom hc h.second (fun _ => h.second_ne)
  obtain ⟨F,hF⟩ := clock ho ht (mem_image_of_mem r hx) h.left (by
    rintro _ ⟨y,hy,rfl⟩
    exact ha y hy)
  obtain ⟨G,hG⟩ := clock hu hv (mem_image_of_mem s hx) h.right (by
    rintro _ ⟨y,hy,rfl⟩
    exact hb y hy)
  exact ⟨F,G,hF,hG⟩

end Directed
end Spatial
end Moving
end Heat.Flows
