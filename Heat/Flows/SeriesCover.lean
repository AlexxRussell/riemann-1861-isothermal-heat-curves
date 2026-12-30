module

public import Heat.Flows.SeriesDictionary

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

def code : ℓ²(ℕ,ℝ) := by
  refine ⟨fun n : ℕ => ((2:ℝ)⁻¹)^n,(memℓp_gen_iff (by norm_num)).mpr ?_⟩
  have hh := summable_geometric_of_lt_one (r := ((2:ℝ)⁻¹)^2) (by norm_num) (by norm_num)
  refine hh.congr fun n => ?_
  simp only [ENNReal.toReal_ofNat,norm_pow,norm_inv,Real.norm_ofNat,
    Real.rpow_two]
  rw [←pow_mul,←pow_mul,mul_comm]

variable {S : Scale V} {d : ℕ → V} {w : ℕ → ℕ}

omit [UniformSpace V] [CompleteSpace V] [T2Space V] [IsUniformAddGroup V] [ContinuousSMul ℝ V] in
lemma telescopes (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), code i • atom d w i = d (w n) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    change ((2:ℝ)⁻¹)^0 • d (w 0) = _
    rw [pow_zero,one_smul]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,atom]
    change d (w n) + ((2:ℝ)⁻¹)^(n+1) • ((2:ℝ)^(n+1) • _) = _
    rw [smul_smul,←mul_pow,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow,one_smul]
    abel

/-- One fixed countable dense dictionary suffices. The parameters
only select indices and the same square-summable code works for every target. -/
theorem covers (S : Scale V) (hd : DenseRange d) (y : V) :
    ∃ (w : ℕ → ℕ) (h : S.rapid (atom d w)), Scale.operator h code = y := by
  obtain ⟨w,hw⟩ := S.choose hd y
  have ha := Scale.admissible hw
  refine ⟨w,ha,?_⟩
  have h := (ha.scaled code).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h ((Scale.tends hw).congr' (Eventually.of_forall fun n =>
    (telescopes (d := d) (w := w) n).symm))

end Series
end Heat.Flows
