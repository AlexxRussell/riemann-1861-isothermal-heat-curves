module

public import Heat.Flows.JetParametrization
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Avoid
open TopologicalSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type} {k : ℕ}


abbrev Space (k : ℕ) := Fin k → ℝ

def high (U : Submodule ℝ (ι → ℝ)) (k : ℕ) : Prop :=
  ¬ (FiniteDimensional ℝ U ∧ Module.finrank ℝ U < k)

def sample (U : Submodule ℝ (ι → ℝ)) (a : Fin k → ι) : U →ₗ[ℝ] Space k :=
  LinearMap.pi fun i => (LinearMap.proj (a i)).comp U.subtype

theorem extract (U : Submodule ℝ (ι → ℝ)) (h : high U k) :
    ∃ a : Fin k → ι, Function.Surjective (sample U a) := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0,fun _ => ⟨0,funext fun i => Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih fun ⟨hf,he⟩ => h ⟨hf,by omega⟩
    have hn : ¬ Function.Injective (sample U a) := by
      intro hj
      let h₀ := FiniteDimensional.of_injective (sample U a) hj
      have h₁ := LinearMap.finrank_le_finrank_of_injective hj
      rw [show Module.finrank ℝ (Space k) = k from Module.finrank_fin_fun ℝ] at h₁
      exact h ⟨h₀,by omega⟩
    obtain ⟨v,hv,he⟩ : ∃ v, sample U a v = 0 ∧ v ≠ 0 := by
      by_contra! hg
      exact hn ((injective_iff_map_eq_zero _).mpr hg)
    obtain ⟨j,hj⟩ : ∃ j, v.val j ≠ 0 := by
      by_contra! hz
      exact he (Subtype.ext (funext hz))
    refine ⟨Fin.cons j a,fun z => ?_⟩
    obtain ⟨u,hu⟩ := ha (fun i => z i.succ)
    refine ⟨u + ((z 0-u.val j)/v.val j) • v,funext ?_⟩
    intro i
    change u.val ((Fin.cons j a : Fin (k+1) → ι) i) + (z 0-u.val j)/v.val j * v.val ((Fin.cons j a : Fin (k+1) → ι) i) = z i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero,div_mul_cancel₀ _ hj]; ring
    | succ i =>
      have h₁ : v.val (a i) = 0 := congrFun hv i
      have h₂ : u.val (a i) = z i.succ := congrFun hu i
      rw [Fin.cons_succ,h₁,h₂,mul_zero,add_zero]

end Avoid
end Heat.Flows
