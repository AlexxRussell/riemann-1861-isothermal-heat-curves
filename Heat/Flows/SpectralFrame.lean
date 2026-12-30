module

public import Heat.Flows.SpectralResidue

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

variable {N M : Space} {d a : P} {x y : Vec}


/-- A diagonal presentation. Zero entries mark the free directions. -/
structure Frame (N : Space) where
  b : Basis (Fin 4) P Vec
  a : Fin 4 → P
  entry : ∀ i, a i • b i ∈ N
  divides : ∀ x ∈ N, ∀ i, a i ∣ b.repr x i

def frame (N : Space) : Frame N := by
  classical
  let s := (N.smithNormalForm (Pi.basisFun P (Fin 4))).2
  let a := Function.extend s.f s.a (fun _ => 0)
  have hi (j) : a (s.f j) = s.a j := s.f.injective.extend_apply _ _ j
  have hz (i) (h : i ∉ Set.range s.f) : a i = 0 :=
    Function.extend_apply' _ _ _ h
  refine ⟨s.bM,a,?_,?_⟩
  · intro i
    by_cases h : i ∈ Set.range s.f
    · obtain ⟨j,rfl⟩ := h
      rw [hi,← s.snf]
      exact (s.bN j).property
    rw [hz i h,zero_smul]
    exact N.zero_mem
  intro x hx i
  by_cases h : i ∈ Set.range s.f
  · obtain ⟨j,rfl⟩ := h
    rw [hi]
    have he := s.repr_apply_embedding_eq_repr_smul (⟨x,hx⟩ : N) (i := j)
    rw [map_smul,smul_apply] at he
    exact ⟨_,he⟩
  rw [s.repr_eq_zero_of_notMem_range (⟨x,hx⟩ : N) h]
  exact dvd_zero _

namespace Frame
variable (s : Frame N)

lemma test (x : Vec) : x ∈ N ↔ ∀ i, s.a i ∣ s.b.repr x i := by
  refine ⟨s.divides x,fun h => ?_⟩
  rw [← s.b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨c,hc⟩ := h i
  rw [hc,mul_comm,mul_smul]
  exact N.smul_mem c (s.entry i)

/-- The free rank and the total real dimension of the torsion. -/
def free := (Finset.univ.filter fun i => s.a i = 0).card

def torsion := ∑ i, (s.a i).natDegree

def divisor := ∏ i, if s.a i = 0 then 1 else s.a i

lemma nonzero : s.divisor ≠ 0 := by
  unfold divisor
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by split <;> simp_all

lemma factor (i) (hi : s.a i ≠ 0) : s.a i ∣ s.divisor := by
  simpa [hi,divisor] using Finset.dvd_prod_of_mem (fun j => if s.a j = 0 then 1 else s.a j)
    (Finset.mem_univ i)

end Frame

end Spectral
end Heat.Flows
