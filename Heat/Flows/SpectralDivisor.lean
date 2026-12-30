module

public import Heat.Flows.SpectralSelect
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

variable {N M : Space} {d a : P} {x y : Vec}

open Matrix
variable {A B : Matrix (Fin 4) (Fin 4) P} {D : Finset (Fin 4)}

namespace Frame
variable (s : Frame N)

def clean (v : Vec) := ∀ j, s.a j ≠ 0 → s.a j ∣ s.b.repr v j

lemma clean_of (hx : x ∈ N) : s.clean x := fun _ _ => s.divides _ hx _

lemma project (x : Vec) : ∃ y : Vec, s.clean y ∧ s.divisor • (x-y) ∈ N := by
  let v : Vec := fun i => if s.a i = 0 then s.b.repr x i else 0
  let y := s.b.equivFun.symm v
  have he (i : Fin 4) : s.b.repr y i = v i :=
    congrFun (s.b.equivFun.apply_symm_apply v) i
  refine ⟨y,fun i hi => ?_,(s.test _).mpr fun i => ?_⟩
  · rw [he]
    simp [v,hi]
  rw [map_smul,smul_apply,smul_eq_mul]
  by_cases h : s.a i = 0
  · rw [map_sub,_root_.sub_apply,he,show v i = _ from ite_eq_left h,sub_self,mul_zero]
    exact dvd_zero _
  exact dvd_mul_of_dvd_left (s.factor i h) _

lemma divides_det (h : ∀ i, s.clean (A i)) : s.divisor ∣ A.det := by
  let v := fun j => if s.a j = 0 then 1 else s.a j
  have hd (i j : Fin 4) : v j ∣ s.b.repr (A i) j := by
    unfold v
    split
    · exact one_dvd _
    exact h i _ ‹_›
  choose c hc using hd
  let C := Matrix.of c
  let B := Matrix.of fun i j => s.b i j
  have he : A = (Matrix.of fun i j => v j * C i j) * B := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    have he := congrFun (s.b.sum_repr (A i)) j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hc] at he
    exact he.symm
  rw [he,det_mul,det_mul_row]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

end Frame

end Spectral
end Heat.Flows
