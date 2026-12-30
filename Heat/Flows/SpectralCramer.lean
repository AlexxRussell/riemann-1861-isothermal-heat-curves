module

public import Heat.Flows.SpectralBudget
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
variable {R : Type*} [CommRing R]
    {A B : Matrix (Fin 4) (Fin 4) R} {v : Fin 4 → R} {I : Set (Fin 4)}

def part (A : Matrix (Fin 4) (Fin 4) R) (I : Set (Fin 4)) : Submodule R (Fin 4 → R) :=
  Submodule.span R (A '' I)

lemma row_mem {i} (hi : i ∈ I) : A i ∈ part A I := Submodule.subset_span ⟨i,hi,rfl⟩

lemma replace_zero (h : v ∈ part A I) (hb : ∀ i ∈ I, B i = A i) {k : Fin 4} (hk : k ∉ I) :
    (B.updateRow k v).det = 0 := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,hj,rfl⟩ := hv
    rw [← hb j hj]
    apply det_updateRow_eq_zero
    exact fun he => hk (he.symm ▸ hj)
  | zero => exact det_eq_zero_of_row_eq_zero k (by simp)
  | add v w _ _ hv hw => rw [det_updateRow_add,hv,hw,zero_add]
  | smul c v _ hv => rw [det_updateRow_smul,hv,mul_zero]

lemma cramer (h : IsUnit A.det)
    (hv : ∀ i ∉ I, (A.updateRow i v).det = 0) : v ∈ part A I := by
  have he : (∑ i, (A.updateRow i v).det • A i) = A.det • v := by
    have hc := Aᵀ.mulVec_cramer v
    rw [det_transpose] at hc
    funext j
    have hj := congrFun hc j
    simp only [mulVec,dotProduct,transpose_apply,cramer_transpose_apply] at hj
    rw [← hj,Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨u,hu⟩ := h.exists_left_inv
  rw [← one_smul R v,← hu,mul_smul,← he]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ I
  · exact Submodule.smul_mem _ _ (row_mem hi)
  rw [hv i hi,zero_smul]
  exact Submodule.zero_mem _

end Spectral
end Heat.Flows
