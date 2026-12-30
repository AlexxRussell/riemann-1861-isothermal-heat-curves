module

public import Heat.Flows.FrobeniusTime
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


structure Segment where
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi

namespace Segment

variable (J : Segment)

abbrev whole := Icc J.lo J.hi
abbrev inner := Ioo J.lo J.hi

def clip := projIcc J.lo J.hi J.le

lemma inside {x : ℝ} (hx : x ∈ J.whole) : (J.clip x).val = x :=
  congrArg Subtype.val (projIcc_of_mem J.le hx)

lemma inner_subset : J.inner ⊆ J.whole := Ioo_subset_Icc_self

lemma nearby {x : ℝ} (hx : x ∈ J.inner) : ∀ᶠ y in 𝓝 x, (J.clip y).val = y :=
  (isOpen_Ioo.eventually_mem hx).mono fun _ h => J.inside (J.inner_subset h)

abbrev Bundle (E : Type*) [NormedAddCommGroup E] := C(↥J.whole,E) × C(↥J.whole,E)

/-- The graph of the derivative in the uniform product space. Only
the interior of the interval needs a two-sided derivative. -/
def space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (J.Bundle E) where
  carrier := {f | ∀ x ∈ J.inner, HasDerivAt (fun t => f.1 (J.clip t)) (f.2 (J.clip x)) x}
  zero_mem' := fun x _ => hasDerivAt_const x 0
  add_mem' := fun hf hg x hx => (hf x hx).add (hg x hx)
  smul_mem' := fun c _ hf x hx => (hf x hx).const_smul c

theorem closed : IsClosed (J.space E : Set (J.Bundle E)) := by
  apply isClosed_of_closure_subset
  intro f hf
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hf
  have h₁ := (ContinuousMap.tendsto_iff_tendstoUniformly.mp ht.fst_nhds).comp J.clip
  have h₂ := (ContinuousMap.tendsto_iff_tendstoUniformly.mp ht.snd_nhds).comp J.clip
  intro x hx
  exact hasDerivAt_of_tendstoUniformlyOn (s := J.inner) isOpen_Ioo h₂.tendstoUniformlyOn
    (Eventually.of_forall fun n => hu n) (fun y _ => h₁.tendsto_at y) hx

instance complete [CompleteSpace E] : CompleteSpace (J.space E) :=
  (J.closed (E := E)).completeSpace_coe

end Segment

end Frobenius
end Heat.Flows
