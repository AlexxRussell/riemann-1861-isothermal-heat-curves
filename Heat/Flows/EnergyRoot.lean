module

public import Heat.Flows.EnergyFixed
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Energy
open scoped RealInnerProductSpace
open InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]


/-- Positive square roots for real Hilbert contractions, obtained
directly by norm-convergent iteration on the complement. -/
theorem positive_root {T : H →L[ℝ] H} (hs : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫)
    (ht : ‖1-T‖ ≤ 1) :
    ∃ U : H →L[ℝ] H, U.IsPositive ∧ U*U = T := by
  have hs' (x y : H) : ⟪(1-T) x,y⟫ = ⟪x,(1-T) y⟫ := by
    change ⟪x-T x,y⟫ = ⟪x,y-T y⟫
    rw [inner_sub_left,inner_sub_right,hs]
  obtain ⟨S,hb,hS,he⟩ := Root.fixed_point _ ht hs'
  refine ⟨1-S,⟨?_,?_⟩,?_⟩
  · intro x y
    change ⟪x-S x,y⟫ = ⟪x,y-S y⟫
    rw [inner_sub_left,inner_sub_right,hS]
  · intro x
    change 0 ≤ ⟪x-S x,x⟫
    rw [inner_sub_left,real_inner_self_eq_norm_sq,sq,sub_nonneg]
    have hy : ‖S x‖ ≤ ‖x‖ := (S.le_of_opNorm_le hb x).trans_eq (one_mul _)
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have hh : S+S = 1-T+S*S := by
    calc
      _ = (2:ℝ) • S := (two_smul _ S).symm
      _ = (2:ℝ) • ((1/2:ℝ) • (1-T+S*S)) := congrArg ((2:ℝ) • ·) he
      _ = _ := by rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
  rw [sub_mul,mul_sub,one_mul,one_mul,mul_sub,mul_one]
  calc
    _ = 1+S*S-(S+S) := by abel
    _ = _ := by rw [hh]; abel

variable (L : ℕ → H →L[ℝ] ℝ) {U : H →L[ℝ] H}

lemma root_norm (hp : U.IsPositive) (he : U*U = limitOp L) (x : H) :
    ‖U x‖^2 = ⟪x,limitOp L x⟫ := by
  rw [←real_inner_self_eq_norm_sq,hp.inner_left_eq_inner_right,←he]
  rfl

theorem root_contract (hp : U.IsPositive) (he : U*U = limitOp L) : ‖U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [root_norm L hp he,sq]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (norm_bound L x) (norm_nonneg _))

end Energy
end Heat.Flows
