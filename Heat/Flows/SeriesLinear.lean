module

public import Heat.Flows.SeriesExpansion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Series
open scoped lp Pointwise
open TopologicalSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V] [UniformSpace V]
    [IsUniformAddGroup V] [ContinuousSMul ℝ V] [CompleteSpace V] [T2Space V]

namespace Scale

variable {S : Scale V} {a : ℕ → V}

/-- Uniform control of the tail on the unit ball makes the synthesis map
continuous even when the target is not normable. -/
def operator (h : S.rapid a) : ℓ²(ℕ,ℝ) →L[ℝ] V where
  toLinearMap := expansion h
  cont := by
    refine continuous_of_continuousAt_zero (expansion h) ?_
    rw [ContinuousAt,map_zero]
    intro e he
    obtain ⟨n,hn⟩ := S.basis.mem_iff.mp he
    let P : ℓ²(ℕ,ℝ) → V := fun z => ∑ i ∈ Finset.range (n+3), z i • a i
    have hp : Continuous P := continuous_finsetSum _ fun i _ =>
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).continuous.smul continuous_const
    have hu : S.U (n+1) ∈ 𝓝 (P 0) := by
      have h0 : P 0 = 0 := by simp [P]
      rw [h0]
      exact S.basis.mem_of_mem trivial
    rw [Filter.mem_map]
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℓ²(ℕ,ℝ)) zero_lt_one,
      hp.continuousAt.preimage_mem_nhds hu] with z hz hw
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    apply hn
    apply S.add n
    rw [←sub_add_cancel (expansion h z) (P z)]
    exact Set.add_mem_add (h.remainder z hz' (n+1)) hw

end Scale
end Series
end Heat.Flows
