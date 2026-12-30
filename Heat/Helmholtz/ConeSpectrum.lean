module

public import Heat.Helmholtz.ConeClass

@[expose] public section

/-! Sharp spectral classification on the weighted cone. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Cone

open Weighted

variable {B : Set Point} {x : Point} {f g : ℝ → ℝ} {σ : ℝ}


def Fundamental (B : Set Point) (σ : ℝ) (v w : Scalar) : Prop :=
  (∀ a b c : ℝ, (∀ y ∈ B, a*v y+b*w y+c = 0) → a = 0 ∧ b = 0 ∧ c = 0) ∧
  (∀ u : Scalar, (EigenOn B u σ ∧ ∀ y ∈ B, Helmholtz.Z H (mode exp) u y = 0) ↔
    ∃ a b c : ℝ, σ*c = 0 ∧ ∀ y ∈ B, u y = a*v y+b*w y+c) ∧
  (σ ≠ 0 → σ ≠ 2 → ∀ u : Scalar,
    (Triple B H (mode exp) u 0 2 σ ∧ Belongs B H (mode exp) u .three) ↔
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ y ∈ B, u y = a*v y+b*w y)

theorem fundamental (ho : IsOpen B) (hc : IsPreconnected B) (hB : B ⊆ upper)
    (hn : B.Nonempty) (σ : ℝ) : ∃ v w, Fundamental B σ v w := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨f,hf⟩ := initial σ (s x) 2
  obtain ⟨g,hg⟩ := initial σ (s x) 3
  exact ⟨mode f,mode g,fun _ _ _ => independent_basis ho hB hx hf hg,
    fun _ => spectral_iff ho hc hB hx hf hg,fun h₀ h₂ _ => class_iff ho hc hB hx h₀ h₂ hf hg⟩

theorem triple_exists (ho : IsOpen B) (hc : IsPreconnected B) (hB : B ⊆ upper)
    (hn : B.Nonempty) (h₀ : σ ≠ 0) (h₂ : σ ≠ 2) :
    ∃ v, Triple B H (mode exp) v 0 2 σ ∧ Belongs B H (mode exp) v .three := by
  obtain ⟨v,w,hf⟩ := fundamental ho hc hB hn σ
  exact ⟨v,(hf.2.2 h₀ h₂ v).mpr ⟨1,0,.inl one_ne_zero,by simp⟩⟩

theorem intrinsically_three (ho : IsOpen B) (hc : IsPreconnected B) (hB : B ⊆ upper)
    (hn : B.Nonempty) : pairRank B H (mode exp) = 3 := by
  obtain ⟨v,h,h'⟩ := triple_exists ho hc hB hn one_ne_zero (by norm_num)
  exact (active_rank h ho hc h'.2.1.1).trans h'.2.2

end Cone

end Heat.Helmholtz.Fiber
