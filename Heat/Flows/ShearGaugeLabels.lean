module

public import Heat.Flows.ShearGaugePair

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
    (H : Clock a F (r '' B)) (L : Clock b G (s '' B))
include h H L

omit h in
lemma same : TranslationODE.Same B r s (F ∘ r) (invariant r s F G) := by
  intro x hx y hy
  simp only [Function.comp_apply,invariant]
  constructor
  · rintro ⟨he,hf⟩
    rw [he,hf]
    exact ⟨rfl,rfl⟩
  rintro ⟨he,hf⟩
  rw [he] at hf
  exact ⟨H.injective (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he,
    L.injective (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (sub_left_inj.mp hf)⟩

lemma chart : Snapshot.Chart B (F ∘ r) (invariant r s F G) := by
  refine ⟨h.dom,fun _ hx => (H.comp hx (h.first _ hx)).contDiffAt,
    fun _ hx => (h.analytic H L hx).contDiffAt,?_⟩
  intro x hx
  have h₀ : gradient (F ∘ r) x =
      deriv F (r x) • gradient r x + (0:ℝ) • gradient s x := by
    rw [zero_smul,add_zero,H.gradient_eq hx (h.first _ hx)]
  have h₁ : gradient (invariant r s F G) x =
      (-deriv F (r x)) • gradient r x + deriv G (s x) • gradient s x := by
    rw [h.gradient_invariant H L hx,H.gradient_eq hx (h.first _ hx),
      L.gradient_eq hx (h.second _ hx),neg_smul,sub_eq_add_neg,add_comm]
  rw [regular_transform h₀ h₁,zero_mul,sub_zero]
  exact ⟨mul_ne_zero (H.nonzero (mem_image_of_mem _ hx))
    (L.nonzero (mem_image_of_mem _ hx)),h.reg _ hx⟩

end Directed
end Spatial
end Moving
end Heat.Flows
