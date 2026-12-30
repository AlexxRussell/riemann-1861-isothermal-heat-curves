module

public import Heat.Flows.SpectralDivisor

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

variable {N M : Space} {d a : P} {x y : Vec}

open Matrix
variable {A B : Matrix (Fin 4) (Fin 4) P} {D : Finset (Fin 4)}

def Maximal (N : Space) (D : Finset (Fin 4)) (A : Matrix (Fin 4) (Fin 4) P) :=
  ∀ B : Matrix (Fin 4) (Fin 4) P, (∀ j ∉ D, B j = A j) →
    ∀ i ∈ D, B i ∈ N → B.det = 0

namespace Frame
variable (s : Frame N)

lemma change (h : Maximal N D A) (hB : ∀ j ∉ D, B j = A j)
    {i : Fin 4} (hi : i ∈ D) (y : Vec) (hy : s.divisor • (B i - y) ∈ N) :
    (B.updateRow i y).det = B.det := by
  have hh : (B.updateRow i (s.divisor • (B i - y))).det = 0 := by
    refine h _ (fun j hj => ?_) i hi ?_
    · rw [updateRow_ne (show j ≠ i from fun he => hj (he.symm ▸ hi)),hB _ hj]
    rwa [updateRow_self]
  rw [det_updateRow_smul] at hh
  have he := (mul_eq_zero.mp hh).resolve_left s.nonzero
  have h₁ := det_updateRow_add B i (B i - y) y
  rw [sub_add_cancel,updateRow_eq_self,he,zero_add] at h₁
  exact h₁.symm

theorem maximal_det (h : Maximal N D A) (ha : ∀ j ∉ D, A j ∈ N) :
    s.divisor ∣ A.det := by
  have aux (U : Finset (Fin 4)) (hu : U ⊆ D) :
      ∃ B : Matrix (Fin 4) (Fin 4) P, B.det = A.det ∧
        (∀ j ∉ D, B j = A j) ∧ ∀ j ∈ U, s.clean (B j) := by
    induction U using Finset.induction_on with
    | empty => exact ⟨A,rfl,fun _ _ => rfl,by simp⟩
    | @insert i U hi ih =>
      have hid := hu (Finset.mem_insert_self i U)
      obtain ⟨B,hb,hB,hc⟩ := ih ((Finset.subset_insert _ _).trans hu)
      obtain ⟨y,hy,hh⟩ := s.project (B i)
      refine ⟨B.updateRow i y,(s.change h hB hid y hh).trans hb,fun j hj => ?_,fun j hj => ?_⟩
      · rw [updateRow_ne (show j ≠ i from fun he => hj (he.symm ▸ hid)),hB _ hj]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rwa [updateRow_self]
      rw [updateRow_ne (show j ≠ i from fun he => hi (he ▸ hj))]
      exact hc j hj
  obtain ⟨B,hb,hB,hc⟩ := aux D (Finset.Subset.refl D)
  rw [← hb]
  apply s.divides_det
  intro i
  by_cases hi : i ∈ D
  · exact hc _ hi
  rw [hB _ hi]
  exact s.clean_of (ha _ hi)

end Frame

end Spectral
end Heat.Flows
