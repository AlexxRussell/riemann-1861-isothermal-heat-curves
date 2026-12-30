module

public import Heat.Flows.EnergyBall
public import Mathlib.Topology.Algebra.InfiniteSum.Real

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

/-- The exact image includes the finite-energy boundary, without a
closed-range or dense-domain hypothesis on the rows. -/
theorem range {U : H →L[ℝ] H} (hp : U.IsPositive) (he : U*U = limitOp L) (x : H) :
    x ∈ Set.range U ↔ Summable (fun i => (L i x)^2) := by
  constructor
  · rintro ⟨z,rfl⟩
    have h := (ball L hp he (x := U z) (norm_nonneg z)).mpr ⟨z,le_rfl,rfl⟩
    refine summable_of_sum_range_le (fun i => sq_nonneg _) (c := ‖z‖^2) ?_
    exact fun n => (le_add_of_nonneg_left (sq_nonneg _)).trans (h n)
  intro hh
  let b := ‖x‖^2 + ∑' i, (L i x)^2
  have hb : 0 ≤ b := add_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  have he' (n : ℕ) : cost L n x ≤ (√b)^2 := by
    rw [Real.sq_sqrt hb]
    exact add_le_add_right (hh.sum_le_tsum _ (fun i _ => sq_nonneg _)) _
  obtain ⟨z,_,hz⟩ := (ball L hp he (Real.sqrt_nonneg b)).mp he'
  exact ⟨z,hz⟩

theorem representation :
    ∃ T U : H →L[ℝ] H, T.IsPositive ∧ ‖T‖ ≤ 1 ∧ U.IsPositive ∧ ‖U‖ ≤ 1 ∧ U*U = T ∧
      (∀ x, Tendsto (fun n => resolvent L n x) atTop (𝓝 (T x))) ∧
      (∀ x, x ∈ Set.range U ↔ Summable (fun i => (L i x)^2)) ∧
      ∀ x b, 0 ≤ b → ((∀ n, cost L n x ≤ b^2) ↔ ∃ z, ‖z‖ ≤ b ∧ U z = x) := by
  obtain ⟨U,hp,he⟩ := positive_root (limit_symm L) (complement_contract L)
  exact ⟨limitOp L,U,limit_pos L,limit_contract L,hp,root_contract L hp he,he,
    strong L,range L hp he,fun _ _ hb => ball L hp he hb⟩

end Energy
end Heat.Flows
