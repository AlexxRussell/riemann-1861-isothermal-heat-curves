module

public import Heat.Flows.EnergySynthesis
public import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
public import Mathlib.Topology.Algebra.Group.Pointwise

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

structure Scale (V : Type) [AddCommGroup V] [Module ℝ V] [UniformSpace V] where
  U : ℕ → Set V
  basis : (𝓝 0).HasAntitoneBasis U
  balanced : ∀ n, Balanced ℝ (U n)
  add : ∀ n, U (n+1) + U (n+1) ⊆ U n
  close : ∀ n, closure (U (n+1)) ⊆ U n

omit [CompleteSpace V] [T2Space V] in
theorem has_scale [FirstCountableTopology V] : Nonempty (Scale V) := by
  obtain ⟨U,hb,hu⟩ := exists_nhds_hasAntitoneBasis_balanced_open_add_closure_subset ℝ V
  exact ⟨⟨U,hb,fun n => (hu n).2.1,fun n => (hu n).2.2.1,fun n => (hu n).2.2.2⟩⟩

namespace Scale

variable (S : Scale V)

def rapid (a : ℕ → V) := ∀ n, a (n+1) ∈ S.U (n+1)

omit [IsUniformAddGroup V] [ContinuousSMul ℝ V] [CompleteSpace V] [T2Space V] in
lemma zero (n : ℕ) : (0:V) ∈ S.U n := mem_of_mem_nhds (S.basis.mem_of_mem trivial)

omit [IsUniformAddGroup V] [ContinuousSMul ℝ V] [CompleteSpace V] [T2Space V] in
lemma tail {a : ℕ → V} (ha : S.rapid a) {m : ℕ} (s : Finset ℕ) (hs : ∀ j ∈ s, m < j) :
    ∑ i ∈ s, a i ∈ S.U m := by
  induction s using Finset.induction_on_min generalizing m with
  | empty => simpa using S.zero m
  | insert j s hj ih =>
    have hm := hs j (Finset.mem_insert_self _ _)
    have hj' : j ∉ s := fun he => (lt_irrefl _ (hj j he))
    rw [Finset.sum_insert hj']
    apply S.add m
    refine Set.add_mem_add ?_ (S.basis.antitone hm (ih hj))
    cases j with
    | zero => omega
    | succ j => exact S.basis.antitone hm (ha j)

omit [T2Space V] [ContinuousSMul ℝ V] in
theorem summable {a : ℕ → V} (ha : S.rapid a) : Summable a := by
  apply summable_iff_vanishing.mpr
  intro e he
  obtain ⟨n,hn⟩ := S.basis.mem_iff.mp he
  refine ⟨Finset.range (n+1),fun t ht => hn (S.tail ha t ?_)⟩
  intro j hj
  have hh := Finset.disjoint_left.mp ht hj
  rw [Finset.mem_range] at hh
  omega

end Scale
end Series
end Heat.Flows
