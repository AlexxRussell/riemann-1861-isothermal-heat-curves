module

public import Heat.Flows.ShearGaugeMetric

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

lemma first_ne (hx : x ∈ B) : gradient r x ≠ 0 := Vertical.first_ne h.toLineChart hx
lemma second_ne (hx : x ∈ B) : gradient s x ≠ 0 := Vertical.second_ne h.toLineChart hx

lemma restrict (hs : U ⊆ B) (hu : IsOpen U)
    (ha : ∃ x ∈ U, a (r x) ≠ 0 ∧ b (s x) ≠ 0) : Directed U r s A W V a b :=
  ⟨⟨hu,h.first.mono hs,h.second.mono hs,fun _ hx => h.reg _ (hs hx),
    fun _ hx => h.image _ (hs hx),fun _ ht => h.varies _ (ht.trans hs)⟩,
    fun _ hx => h.perpendicular _ (hs hx),fun _ hx => h.nonnormal _ (hs hx),
    h.left.mono (image_mono hs),h.right.mono (image_mono hs),
    fun _ hx => h.first_velocity _ (hs hx),fun _ hx => h.second_velocity _ (hs hx),ha⟩

lemma active_ball :
    ∃ x ρ, 0 < ρ ∧ ball x ρ ⊆ B ∧ Directed (ball x ρ) r s A W V a b ∧
      (∀ y ∈ ball x ρ, a (r y) ≠ 0) ∧ ∀ y ∈ ball x ρ, b (s y) ≠ 0 := by
  obtain ⟨x,hx,ha,hb⟩ := h.active
  have hl := (h.left _ (mem_image_of_mem r hx)).comp (h.first _ hx)
  have hr := (h.right _ (mem_image_of_mem s hx)).comp (h.second _ hx)
  obtain ⟨ρ,hρ,he⟩ := Sharp.local_ball ((h.dom.eventually_mem hx).and
    ((hl.continuousAt.eventually_ne ha).and (hr.continuousAt.eventually_ne hb)))
  have hu : ball x ρ ⊆ B := fun _ hy => (he _ hy).1
  exact ⟨x,ρ,hρ,hu,h.restrict hu (open_ball _ _) ⟨_,mem_ball hρ,ha,hb⟩,
    fun _ hy => (he _ hy).2.1,fun _ hy => (he _ hy).2.2⟩

end Directed
end Spatial
end Moving
end Heat.Flows
