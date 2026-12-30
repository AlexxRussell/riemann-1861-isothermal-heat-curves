module

public import Heat.Flows.EnergyRoot
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Energy
open scoped RealInnerProductSpace
open InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (L : ℕ → H →L[ℝ] ℝ) {m n : ℕ} {x y : H}

variable {U : H →L[ℝ] H} {b : ℝ}

/-- The exact variational test for membership in the energy ball. -/
lemma variational (x : H) (b : ℝ) :
    (∀ n, cost L n x ≤ b) ↔ ∀ y, 2*⟪x,y⟫ - ⟪y,limitOp L y⟫ ≤ b := by
  constructor
  · intro h y
    apply le_of_tendsto' (tendsto_const_nhds.sub
      (tendsto_const_nhds.inner (𝕜 := ℝ) (strong L y)))
    intro n
    have hc := (sq_nonneg _).trans (lower L n (resolvent L n y - x))
    rw [sub_cost,energy,solve,real_inner_comm x y] at hc
    linarith [h n]
  intro h n
  have he : ⟪normal L n x,x⟫ = cost L n x := by rw [normal_apply,diagonal]
  have hl := limit_le L (normal L n x) n
  rw [inverse',he] at hl
  specialize h (normal L n x)
  rw [real_inner_comm,he] at h
  linarith

lemma dual_bound (hp : U.IsPositive) (he : U*U = limitOp L) (hc : ∀ n, cost L n x ≤ b)
    (y : H) : ⟪x,y⟫^2 ≤ b * ‖U y‖^2 := by
  have hv := (variational L x b).mp hc
  have hq (t : ℝ) : 0 ≤ ‖U y‖^2 * (t*t) + (-2*⟪x,y⟫)*t + b := by
    specialize hv (t • y)
    rw [map_smul,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      ←root_norm L hp he] at hv
    linarith
  have hh := discrim_le_zero hq
  rw [discrim] at hh
  linarith

/-- Exact image of a closed ball under the square root. -/
theorem ball (hp : U.IsPositive) (he : U*U = limitOp L) (hb : 0 ≤ b) :
    (∀ n, cost L n x ≤ b^2) ↔ ∃ z, ‖z‖ ≤ b ∧ U z = x := by
  constructor
  · intro hc
    have hh (c : H →₀ ℝ) :
        (Finsupp.linearCombination ℝ (fun y => ⟪x,y⟫) c)^2 ≤
          b^2 * ⟪Finsupp.linearCombination ℝ (⇑U) c,Finsupp.linearCombination ℝ (⇑U) c⟫ := by
      have hd := dual_bound L hp he hc (Finsupp.linearCombination ℝ id c)
      rw [real_inner_self_eq_norm_sq]
      simpa only [Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,id_eq,real_inner_smul_right,
        smul_eq_mul,map_sum,map_smul] using hd
    obtain ⟨z,hz,hr⟩ := (Heat.gram_test (⇑U) (fun y => ⟪x,y⟫) b hb).mp hh
    exact ⟨z,hz,ext_inner_right ℝ (fun y => (hp.inner_left_eq_inner_right z y).trans (hr y))⟩
  rintro ⟨z,hz,rfl⟩
  apply (variational L _ _).mpr
  intro y
  rw [hp.inner_left_eq_inner_right,←root_norm L hp he]
  have hl := sq_nonneg ‖z-U y‖
  rw [norm_sub_sq_real] at hl
  linarith [(sq_le_sq₀ (norm_nonneg _) hb).mpr hz]

end Energy
end Heat.Flows
