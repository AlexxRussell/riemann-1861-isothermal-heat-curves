module

public import Heat.Flows.FieldInitial
public import Heat.Flows.FiniteKrylov

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Snapshot Thermal FiniteHeat Polynomial

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {a b : Scalar}
    {p : Point} {t : ℝ} {u v : ℝ → Scalar} {ho : IsOpen B} {hi : IsOpen I}

section Chain
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {A : Module.End ℝ V} {z : V} {P : ℝ[X]}

def cycleSpan (A : Module.End ℝ V) (z : V) (n : ℕ) :=
  Submodule.span ℝ (Set.range (fun i : Fin n => (A ^ i.val) z))

instance finiteCycle (A : Module.End ℝ V) (z : V) (n : ℕ) :
    FiniteDimensional ℝ (cycleSpan A z n) :=
  FiniteDimensional.span_of_finite ℝ (finite_range _)

lemma cycle_mem (A : Module.End ℝ V) (z : V) {n k : ℕ} (hk : k < n) :
    (A ^ k) z ∈ cycleSpan A z n := Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩

lemma last_mem (hm : P.Monic) (he : aeval A P z = 0) :
    (A ^ P.natDegree) z ∈ cycleSpan A z P.natDegree := by
  rw [aeval_eq_sum_range,Finset.sum_range_succ,hm.coeff_natDegree,one_smul,
    LinearMap.add_apply,LinearMap.sum_apply] at he
  rw [eq_neg_of_add_eq_zero_right he]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro i hi
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (cycle_mem A z (Finset.mem_range.mp hi))

theorem cycle (hm : P.Monic) (he : aeval A P z = 0) :
    z ∈ cycleSpan A z P.natDegree ∧
      ∀ y ∈ cycleSpan A z P.natDegree, A y ∈ cycleSpan A z P.natDegree := by
  have h (k) (hk : k ≤ P.natDegree) : (A ^ k) z ∈ cycleSpan A z P.natDegree := by
    rcases hk.eq_or_lt with rfl|hl
    · exact last_mem hm he
    exact cycle_mem _ _ hl
  refine ⟨by simpa using h 0 (Nat.zero_le _),?_⟩
  suffices cycleSpan A z P.natDegree ≤ (cycleSpan A z P.natDegree).comap A from fun _ hy => this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hx := h (i.val+1) i.isLt
  rw [pow_succ',mul_apply_eq_comp] at hx
  exact hx

end Chain

end Fields
end Heat.Flows
