module

public import Heat.Flows.SeriesBlock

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

open Function

def blockCode (j : ℕ) : Domain := by
  refine ⟨extend (Nat.pair j) code 0,(memℓp_gen_iff (by norm_num)).mpr ?_⟩
  have hj := (Scale.pair_strict j).injective
  apply (hj.summable_iff ?_).mp
  · have h := (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mp code.memℓp
    simpa only [comp_def,hj.extend_apply] using h
  intro i hi
  rw [extend_apply' _ _ _ hi]
  simp

lemma at_pair (j n : ℕ) : blockCode j (Nat.pair j n) = code n :=
  (Scale.pair_strict j).injective.extend_apply code 0 n

lemma off_pair {j i : ℕ} (h : i ∉ range (Nat.pair j)) : blockCode j i = 0 :=
  extend_apply' (f := Nat.pair j) code (0 : ℕ → ℝ) i h

def weave (d : ℕ → V) (w : ℕ → ℕ → ℕ) (i : ℕ) :=
  atom d (w (Nat.unpair i).1) (Nat.unpair i).2

variable {S : Scale V} {d : ℕ → V} {w : ℕ → ℕ → ℕ}

omit [CompleteSpace V] [T2Space V] [IsUniformAddGroup V] [ContinuousSMul ℝ V] in
lemma weave_rapid (h : ∀ j n, atom d (w j) n ∈ (S.block j).U n) :
    S.rapid (weave d w) := by
  intro n
  simpa [weave,Scale.block] using h (Nat.unpair (n+1)).1 (Nat.unpair (n+1)).2

theorem evaluate (h : S.rapid (weave d w)) (j : ℕ) (y : V)
    (hy : Tendsto (fun n => d (w j n)) atTop (𝓝 y)) :
    Scale.operator h (blockCode j) = y := by
  let f := fun i => blockCode j i • weave d w i
  have hj := (Scale.pair_strict j).injective
  have hs : support f ⊆ range (Nat.pair j) := by
    intro i hi
    by_contra hg
    exact hi (by simp [f,off_pair hg])
  have hh : HasSum (fun i => f (Nat.pair j i)) (Scale.operator h (blockCode j)) := by
    change HasSum _ (∑' i, f i)
    rw [←hj.tsum_eq hs]
    exact ((h.scaled (blockCode j)).comp_injective hj).hasSum
  have ht := hh.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique ht
  refine hy.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,f,at_pair,weave,Nat.unpair_pair,telescopes]

/-- Simultaneous synthesis. The weights can be chosen so that one
operator covers any prescribed countable collection of records. -/
theorem covers_sequence (S : Scale V) (hd : DenseRange d) (y : ℕ → V) :
    ∃ (w : ℕ → ℕ → ℕ) (h : S.rapid (weave d w)), ∀ j, y j ∈ range (Scale.operator h) := by
  choose w hw hh using fun j => S.scaled_choice hd j (y j)
  have ha := weave_rapid hw
  refine ⟨w,ha,fun j => ?_⟩
  obtain ⟨c,hc,ht⟩ := hh j
  exact ⟨c⁻¹ • blockCode j,by rw [map_smul,evaluate ha j _ ht,inv_smul_smul₀ hc]⟩

end Series
end Heat.Flows
