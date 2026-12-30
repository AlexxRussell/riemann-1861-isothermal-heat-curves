module

public import Heat.Flows.SeriesLinear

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

def atom (d : ℕ → V) (w : ℕ → ℕ) : ℕ → V
  | 0 => d (w 0)
  | n+1 => (2:ℝ)^(n+1) • (d (w (n+1)) - d (w n))

namespace Scale
variable (S : Scale V) {d : ℕ → V}

omit [CompleteSpace V] [T2Space V] in
lemma choose (hd : DenseRange d) (y : V) :
    ∃ w : ℕ → ℕ, ∀ n : ℕ, (2:ℝ)^(n+1) • (d (w n)-y) ∈ S.U (n+2) := by
  have he (n : ℕ) : ∃ i : ℕ, (2:ℝ)^(n+1) • (d i-y) ∈ S.U (n+2) := by
    have hg : Continuous (fun z : V => (2:ℝ)^(n+1) • (z-y)) := by fun_prop
    have h0 : S.U (n+2) ∈ 𝓝 ((fun z : V => (2:ℝ)^(n+1) • (z-y)) y) := by
      simp only [sub_self,smul_zero]
      exact S.basis.mem_of_mem trivial
    obtain ⟨_,hh,i,rfl⟩ := mem_closure_iff_nhds.mp (hd y) _
      (hg.continuousAt.preimage_mem_nhds h0)
    exact ⟨i,hh⟩
  choose w hw using he
  exact ⟨w,hw⟩

variable {S} {w : ℕ → ℕ} {y : V}

omit [CompleteSpace V] [T2Space V] [IsUniformAddGroup V] [ContinuousSMul ℝ V] in
lemma admissible (h : ∀ n : ℕ, (2:ℝ)^(n+1) • (d (w n)-y) ∈ S.U (n+2)) :
    S.rapid (atom d w) := by
  intro n
  apply S.add (n+1)
  have h₁ := (S.balanced (n+2)).smul_mem (a := (2:ℝ)⁻¹) (by norm_num)
    (S.basis.antitone (show n+2 ≤ n+1+2 by omega) (h (n+1)))
  have h₂ := (S.balanced (n+2)).smul_mem (a := (-1:ℝ)) (by norm_num) (h n)
  have h₃ := Set.add_mem_add h₁ h₂
  rw [smul_smul,pow_succ (2:ℝ) (n+1),mul_comm ((2:ℝ)^(n+1)),←mul_assoc,
    inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul,neg_one_smul,
    ←sub_eq_add_neg,←smul_sub,sub_sub_sub_cancel_right] at h₃
  exact h₃

omit [CompleteSpace V] [T2Space V] [ContinuousSMul ℝ V] in
lemma tends (h : ∀ n : ℕ, (2:ℝ)^(n+1) • (d (w n)-y) ∈ S.U (n+2)) :
    Tendsto (fun n => d (w n)) atTop (𝓝 y) := by
  suffices h0 : Tendsto (fun n => d (w n) - y) atTop (𝓝 0) by
    simpa using h0.add_const y
  intro e he
  obtain ⟨m,hm⟩ := S.basis.mem_iff.mp he
  rw [Filter.mem_map]
  filter_upwards [eventually_ge_atTop m] with n hn
  have hn' : ‖((2:ℝ)^(n+1))⁻¹‖ ≤ 1 := by
    rw [norm_inv,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hg := (S.balanced (n+2)).smul_mem hn' (h n)
  rw [inv_smul_smul₀ (by positivity : (2:ℝ)^(n+1) ≠ 0)] at hg
  exact hm (S.basis.antitone (by omega : m ≤ n+2) hg)

end Scale
end Series
end Heat.Flows
