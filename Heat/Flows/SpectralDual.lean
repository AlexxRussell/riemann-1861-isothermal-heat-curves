module

public import Heat.Flows.SpectralFrame
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

variable {N M : Space} {d a : P} {x y : Vec}


def Null (N : Space) (d : P) : Submodule ℝ (Vec →ₗ[P] Residue d) where
  carrier := {l | ∀ x ∈ N, l x = 0}
  zero_mem' := by intro _ _; rfl
  add_mem' := fun {_ _} h k x hx => by rw [LinearMap.add_apply,h x hx,k x hx,zero_add]
  smul_mem' := fun c _ h x hx => by rw [LinearMap.smul_apply,h x hx,smul_zero]

namespace Frame
variable (s : Frame N)

lemma degree : s.divisor.natDegree = s.torsion := by
  unfold divisor torsion
  rw [natDegree_prod _ _ (Finset.prod_ne_zero_iff.mp s.nonzero)]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

lemma entries (l : Vec →ₗ[P] Residue d) :
    l ∈ Null N d ↔ ∀ i, action d (s.a i) (l (s.b i)) = 0 := by
  constructor
  · intro h i
    rw [action_eq,← map_smul]
    exact h _ (s.entry i)
  intro h v hv
  rw [← s.b.sum_repr v,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨u,hu⟩ := s.divides v hv i
  have hz := h i
  rw [action_eq] at hz
  rw [map_smul,hu,mul_comm,mul_smul,hz,smul_zero]

def dual (d : P) :
    Null N d ≃ₗ[ℝ] ((i : Fin 4) → LinearMap.ker (action d (s.a i))) where
  toFun l i := ⟨l.val (s.b i),(s.entries _).mp l.property i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨s.b.constr ℝ (fun i => (y i).val),
    (s.entries _).mpr fun i => by rw [s.b.constr_basis];exact (y i).property⟩
  left_inv l := Subtype.ext (s.b.constr_self ℝ _)
  right_inv y := funext fun i => Subtype.ext (s.b.constr_basis _ _ _)

end Frame

end Spectral
end Heat.Flows
