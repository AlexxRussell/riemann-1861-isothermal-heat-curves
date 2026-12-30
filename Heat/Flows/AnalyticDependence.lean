module

public import Heat.Flows.AnalyticRows
public import Mathlib.Algebra.Polynomial.OfFn

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace SpatialField
open Thermal FiniteHeat Polynomial
open scoped Topology

open Shift

lemma shift_power {K : Type} [Field K] (f : ℕ → K) (n j : ℕ) :
    ((step K ^ j) f) n = f (n+j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change ((step K ^ j) f) (n+1) = _
    rw [ih]
    congr 1
    omega

lemma expand {K : Type} [Field K] (f : ℕ → K) (n : ℕ) (P : K[X]) (h : P.natDegree ≤ 3) :
    act P f n = ∑ i : Fin 4, P.coeff i.val * f (n+i.val) := by
  rw [act,aeval_eq_sum_range' (show P.natDegree < 4 by omega),LinearMap.sum_apply,
    Finset.sum_apply,←Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,shift_power]

variable {U : Region} {J : Type*}

def rows (F : J → ℕ → RingOf U) : Set (Fin 4 → RingOf U) :=
  {v | ∃ a i n, ∀ j, v j = partialD U i (F a (n+j.val))}

def sequences (K : Type) [Field K] [Algebra (RingOf U) K]
    (F : J → ℕ → RingOf U) (a : J) (n : ℕ) : K := embed U K (F a n)

variable (K : Type) [Field K] [Algebra (RingOf U) K] [IsFractionRing (RingOf U) K]

theorem dependence (F : J → ℕ → RingOf U)
    (c : U.space → Fin 4 → ℝ) (hc : ∀ x, c x ≠ 0) (hs : rows F ⊆ kernelRows U c) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ 3 ∧ P ∈ ideal (D U K) (sequences K F) := by
  classical
  obtain ⟨d,hd,he⟩ := relation U K c hc hs
  have hn : (Polynomial.ofFn 4 d).natDegree ≤ 3 :=
    Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) d)
  refine ⟨Polynomial.ofFn 4 d,fun hz => hd ?_,hn,?_⟩
  · funext i
    exact (ofFn_coeff_eq_val_of_lt d i.isLt).symm.trans
      (by simp [hz])
  intro a i
  funext n
  rw [expand _ _ _ hn]
  have hh := he (fun j : Fin 4 => partialD U i (F a (n+j.val)))
    ⟨a,i,n,fun _ => rfl⟩
  simpa only [Shift.diff,Function.comp_apply,sequences,D_embed,ofFn_coeff_eq_val_of_lt d
    (Fin.isLt _),Fin.eta,Pi.zero_apply] using hh

end SpatialField
end Heat.Flows
