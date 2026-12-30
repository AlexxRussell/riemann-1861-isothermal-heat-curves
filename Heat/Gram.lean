module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The simultaneous realization step for heat-flow moments

The inequality ranges over every finitely supported real linear combination
of the rows. It is the quadratic-form version of the finite Gram tests.
The conclusion supplies a single vector representing all rows at once.
-/

noncomputable section
namespace Heat
open scoped RealInnerProductSpace
open InnerProductSpace

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem factor_bound (R : (I →₀ ℝ) →ₗ[ℝ] H) (b : (I →₀ ℝ) →ₗ[ℝ] ℝ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ c, ‖b c‖ ≤ M * ‖R c‖) :
    ∃ u : H, ‖u‖ ≤ M ∧ ∀ c, ⟪u, R c⟫ = b c := by
  obtain ⟨s, hs⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  have section_eq (y : LinearMap.range R) : R (s y) = (y : H) :=
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  let f := b.comp s
  have bound (y : LinearMap.range R) : ‖f y‖ ≤ M * ‖y‖ := by
    change ‖b (s y)‖ ≤ M * ‖(y : H)‖
    simpa only [section_eq] using h (s y)
  have factor (c : I →₀ ℝ) : f (R.rangeRestrict c) = b c := by
    have he : R (s (R.rangeRestrict c) - c) = 0 := by
      rw [map_sub, section_eq]
      exact sub_self _
    have hb := h (s (R.rangeRestrict c) - c)
    rw [he, norm_zero, mul_zero] at hb
    have hh := norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
    rw [map_sub, sub_eq_zero] at hh
    exact hh
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq (LinearMap.range R) (f.mkContinuous M bound)
  refine ⟨(toDual ℝ H).symm g, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact f.mkContinuous_norm_le hM bound
  · intro c
    rw [toDual_symm_apply]
    exact (hg (R.rangeRestrict c)).trans (factor c)

theorem simultaneous (r : I → H) (b : I → ℝ) (M : ℝ) (hM : 0 ≤ M) :
    (∀ c : I →₀ ℝ, ‖Finsupp.linearCombination ℝ b c‖ ≤
       M * ‖Finsupp.linearCombination ℝ r c‖) ↔
    (∃ u : H, ‖u‖ ≤ M ∧ ∀ i, ⟪u, r i⟫ = b i) := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := factor_bound _ _ hM h
    refine ⟨u, hu, fun i => ?_⟩
    simpa using he (Finsupp.single i 1)
  · rintro ⟨u,hu,he⟩ c
    have rep : ⟪u, Finsupp.linearCombination ℝ r c⟫ = Finsupp.linearCombination ℝ b c := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum,
        real_inner_smul_right, he, smul_eq_mul]
    rw [← rep]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))

theorem gram_test (r : I → H) (b : I → ℝ) (M : ℝ) (hM : 0 ≤ M) :
    (∀ c : I →₀ ℝ,
      (Finsupp.linearCombination ℝ b c)^2 ≤
        M^2 * ⟪Finsupp.linearCombination ℝ r c, Finsupp.linearCombination ℝ r c⟫) ↔
    (∃ u : H, ‖u‖ ≤ M ∧ ∀ i, ⟪u, r i⟫ = b i) := by
  rw [← simultaneous r b M hM]
  apply forall_congr'
  intro c
  rw [real_inner_self_eq_norm_sq, ← mul_pow, Real.norm_eq_abs,
      ← sq_abs (Finsupp.linearCombination ℝ b c)]
  exact sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM (norm_nonneg _))

end Heat
