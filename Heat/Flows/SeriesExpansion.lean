module

public import Heat.Flows.SeriesScale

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

omit [T2Space V] [CompleteSpace V] [IsUniformAddGroup V] [ContinuousSMul ℝ V] in
lemma rapid.mult (h : S.rapid a) (z : ℓ²(ℕ,ℝ)) (hz : ‖z‖ ≤ 1) :
    S.rapid (fun n => z n • a n) :=
  fun n => (S.balanced (n+1)).smul_mem
    ((lp.norm_apply_le_norm (by norm_num) z _).trans hz) (h n)

omit [T2Space V] in
theorem rapid.scaled (h : S.rapid a) (z : ℓ²(ℕ,ℝ)) : Summable (fun n => z n • a n) := by
  by_cases hz : z = 0
  · subst z
    exact S.summable (h.mult 0 (by simp))
  have hn : ‖(‖z‖⁻¹:ℝ) • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hh := (S.summable (h.mult _ hn)).const_smul ‖z‖
  refine hh.congr fun n => ?_
  change ‖z‖ • ((‖z‖⁻¹*z n) • a n) = _
  rw [smul_smul,←mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]

def expansion (h : S.rapid a) : ℓ²(ℕ,ℝ) →ₗ[ℝ] V where
  toFun z := ∑' n, z n • a n
  map_add' z w := by
    rw [←(h.scaled z).tsum_add (h.scaled w)]
    exact tsum_congr fun n => add_smul (z n) (w n) (a n)
  map_smul' c z := by
    rw [RingHom.id_apply,←(h.scaled z).tsum_const_smul]
    exact tsum_congr fun n => (smul_smul c (z n) (a n)).symm

lemma rapid.remainder (h : S.rapid a) (z : ℓ²(ℕ,ℝ)) (hz : ‖z‖ ≤ 1) (m : ℕ) :
    expansion h z - ∑ i ∈ Finset.range (m+2), z i • a i ∈ S.U m := by
  apply S.close
  have ht : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, z i • a i) atTop (𝓝 (expansion h z)) :=
    (h.scaled z).hasSum
  apply mem_closure_of_tendsto (ht.sub tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop (Finset.range (m+2))] with s hs
  rw [←Finset.sum_sdiff_eq_sub hs]
  apply S.tail (h.mult z hz)
  intro j hj
  have he := (Finset.mem_sdiff.mp hj).2
  rw [Finset.mem_range] at he
  omega

end Scale
end Series
end Heat.Flows
