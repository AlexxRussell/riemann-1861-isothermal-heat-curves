module

public import Heat.Flows.SeriesRows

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
variable (S : Scale V)

lemma pair_strict (j : ℕ) : StrictMono (Nat.pair j) :=
  fun _ _ => Nat.pair_lt_pair_right j

def block (j : ℕ) : Scale V where
  U n := S.U (Nat.pair j n)
  basis := S.basis.comp_strictMono (pair_strict j)
  balanced _ := S.balanced _
  add n := by
    have h := S.basis.antitone (show Nat.pair j n + 1 ≤ Nat.pair j (n+1) from
      pair_strict j n.lt_succ_self)
    exact (Set.add_subset_add h h).trans (S.add _)
  close n := by
    have h := S.basis.antitone (show Nat.pair j n + 1 ≤ Nat.pair j (n+1) from
      pair_strict j n.lt_succ_self)
    exact (closure_mono h).trans (S.close _)

variable {d : ℕ → V}

omit [CompleteSpace V] [T2Space V] in
lemma scaled_choice (hd : DenseRange d) (j : ℕ) (y : V) :
    ∃ w : ℕ → ℕ, (∀ n, atom d w n ∈ (S.block j).U n) ∧
      ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun n => d (w n)) atTop (𝓝 (c • y)) := by
  let A := S.block j
  have hc : Continuous (fun c : ℝ => c • y) := continuous_id.smul continuous_const
  have hg : ∀ᶠ c : ℝ in 𝓝[>] 0, c • y ∈ A.U 1 :=
    (hc.continuousAt.mono_left nhdsWithin_le_nhds).eventually
      (show A.U 1 ∈ 𝓝 ((0:ℝ) • y) by rw [zero_smul]; exact A.basis.mem_of_mem trivial)
  obtain ⟨c,hc',hc₀⟩ := (hg.and eventually_mem_nhdsWithin).exists
  obtain ⟨w,hw⟩ := A.choose hd (c • y)
  refine ⟨w,?_,c,(show 0 < c from hc₀).ne',tends hw⟩
  rintro (_|n)
  · change d (w 0) ∈ A.U 0
    have h₀ := (A.balanced 2).smul_mem (a := (2:ℝ)⁻¹) (by norm_num) (hw 0)
    rw [pow_one,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h₀
    rw [←sub_add_cancel (d (w 0)) (c • y)]
    exact A.add 0 (Set.add_mem_add (A.basis.antitone (by decide : 1 ≤ 2) h₀) hc')
  exact admissible hw n

end Scale
end Series
end Heat.Flows
