module

public import Heat.Flows.EnergyGap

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

def point (x : H) : H := Classical.choose (cauchySeq_tendsto_of_complete (strong_cauchy L x))

theorem tendsto_point (x : H) : Tendsto (fun n => resolvent L n x) atTop (𝓝 (point L x)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (strong_cauchy L x))

lemma point_bound (x : H) : ‖point L x‖^2 ≤ ⟪x,point L x⟫ := by
  have h := tendsto_point L x
  apply le_of_tendsto_of_tendsto' (h.norm.pow 2) (tendsto_const_nhds.inner (𝕜 := ℝ) h)
  intro n
  exact (lower L n _).trans_eq (energy L n x)

lemma norm_bound (x : H) : ‖point L x‖ ≤ ‖x‖ := by
  have h := (point_bound L x).trans (real_inner_le_norm x (point L x))
  by_cases hp : 0 < ‖point L x‖
  · rw [sq] at h
    exact le_of_mul_le_mul_right h hp
  exact (le_of_not_gt hp).trans (norm_nonneg _)

def limitOp : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := point L
      map_add' := by
        intro a b
        apply tendsto_nhds_unique (tendsto_point L (a+b))
        simpa only [map_add] using (tendsto_point L a).add (tendsto_point L b)
      map_smul' := by
        intro c a
        apply tendsto_nhds_unique (tendsto_point L (c • a))
        simpa only [map_smul,RingHom.id_apply] using (tendsto_point L a).const_smul c }
    1 (fun x => by rw [one_mul]; exact norm_bound L x)

/-- The inverse normal operators converge strongly. -/
theorem strong (x : H) : Tendsto (fun n => resolvent L n x) atTop (𝓝 (limitOp L x)) :=
  tendsto_point L x

lemma limit_le (x : H) (n : ℕ) : ⟪x,limitOp L x⟫ ≤ ⟪x,resolvent L n x⟫ := by
  apply le_of_tendsto (tendsto_const_nhds.inner (𝕜 := ℝ) (strong L x))
  exact (eventually_ge_atTop n).mono fun _ hh => decreasing L x hh

theorem limit_symm (x y : H) : ⟪limitOp L x,y⟫ = ⟪x,limitOp L y⟫ := by
  apply tendsto_nhds_unique ((strong L x).inner (𝕜 := ℝ) tendsto_const_nhds)
  simpa only [self_adj] using (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (strong L y)

theorem limit_pos : (limitOp L).IsPositive := by
  refine ⟨limit_symm L,fun x => ?_⟩
  change 0 ≤ ⟪limitOp L x,x⟫
  rw [real_inner_comm]
  exact (sq_nonneg _).trans (point_bound L x)

theorem limit_contract : ‖limitOp L‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by rw [one_mul]; exact norm_bound L x)

theorem complement_contract : ‖(1 : H →L[ℝ] H) - limitOp L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change ‖x - point L x‖ ≤ ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real]
  nlinarith [point_bound L x]

end Energy
end Heat.Flows
