module

public import Heat.Flows.EqualChain
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


open Polynomial

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {A : Module.End ℝ V}
    {z : ℕ → V} {L : V →ₗ[ℝ] ℝ} {P : ℝ[X]}

/-- A nonzero observation on the first level above the constants
cannot satisfy any uniform recurrence on the entire chain. -/
theorem no_recurrence (hg : A (z 0) = 0)
    (hs : ∀ n, ∃ c : ℝ, c ≠ 0 ∧ A (z (n+1)) = c • z n)
    (h₀ : L (z 0) = 0) (h₁ : L (z 1) ≠ 0)
    (he : ∀ n, L (aeval A P (z n)) = 0) : P = 0 := by
  generalize ht : P.natDegree = m
  induction m using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    have hd := he 1
    obtain ⟨c,_,hc⟩ := hs 0
    have hq : aeval A P.divX (z 0) = P.divX.eval 0 • z 0 :=
      Module.End.aeval_apply_of_mem_apply_eq_smul (hg.trans (zero_smul ℝ _).symm)
    rw [←divX_mul_X_add P,map_add,map_mul,aeval_X,aeval_C,LinearMap.add_apply,
      mul_apply_eq_comp,hc,map_smul,hq,Module.algebraMap_end_apply,map_add,map_smul,
      map_smul,map_smul,h₀,smul_zero,smul_zero,zero_add,smul_eq_mul] at hd
    obtain ⟨Q,rfl⟩ := X_dvd_iff.mpr ((mul_eq_zero.mp hd).resolve_right h₁)
    by_cases hz : Q = 0
    · rw [hz,mul_zero]
    have ht' := natDegree_X_mul hz
    suffices Q = 0 by rw [this,mul_zero]
    apply ih Q.natDegree (by omega) (P := Q) _ rfl
    intro n
    obtain ⟨d,hd',hs'⟩ := hs n
    specialize he (n+1)
    rw [mul_comm,map_mul,aeval_X,mul_apply_eq_comp,hs',map_smul,map_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hd'

end Linear

end EqualMetric
end Heat.Flows
