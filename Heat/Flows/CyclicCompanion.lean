module

public import Heat.Flows.CyclicRecurrence

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cyclic
open Snapshot FiniteHeat

variable {n d : ℕ} {G : Coeff n →ₗ[ℝ] Point} {A : Coeff n →L[ℝ] Coeff n}
    {v : Coeff n} {x : Point} {E : Point → Point → Prop} {B : Set Point}
    {ho : IsOpen B} {I : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}

variable {c : Coeff d}


def companion (c : Coeff d) : Coeff d →L[ℝ] Coeff d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w i => if h : i.val+1 < d then w ⟨i.val+1,h⟩ else ∑ j, c j * w j
      map_add' := fun v w => by
        funext i
        by_cases h : i.val+1 < d <;> simp [h,mul_add,Finset.sum_add_distrib]
      map_smul' := fun r w => by
        funext i
        by_cases h : i.val+1 < d <;> simp [h,Finset.mul_sum,mul_left_comm] }

def nullSpace (A : Coeff n →L[ℝ] Coeff n) (c : Coeff d) : Submodule ℝ (Coeff n) where
  carrier := {w | Recurs A w c}
  zero_mem' := by simp [Recurs]
  add_mem' := by
    intro v w hv hw
    change Recurs A v c at hv
    change Recurs A w c at hw
    change Recurs A (v+w) c
    simp only [Recurs,map_add,smul_add,Finset.sum_add_distrib]
    rw [show (A^d) v = _ from hv,show (A^d) w = _ from hw]
  smul_mem' := by
    intro r w hw
    change Recurs A w c at hw
    change Recurs A (r • w) c
    simp only [Recurs,map_smul]
    rw [show (A^d) w = _ from hw,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

lemma commute_step (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) (i : ℕ) :
    (A^i) (A v) = A ((A^i) v) := by
  change (A^i * A) v = (A * A^i) v
  rw [← pow_succ,← pow_succ']

lemma Recurs.step (h : Recurs A v c) : Recurs A (A v) c := by
  unfold Recurs at *
  simp only [commute_step,h,map_sum,map_smul]

theorem Recurs.evolution (h : Recurs A v c) (t : ℝ) : Recurs A (evolve A v t) c :=
  evolve_mem (S := nullSpace A c) (fun _ hw => Recurs.step hw) h t

end Cyclic
end Heat.Flows
