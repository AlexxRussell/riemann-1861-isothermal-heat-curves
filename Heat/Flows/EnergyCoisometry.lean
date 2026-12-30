module

public import Heat.Flows.EnergyRange
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Energy
open scoped RealInnerProductSpace
open InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]


open scoped lp
open TopologicalSpace

omit [CompleteSpace H] in
lemma countable_orthogonal [SecondCountableTopology H] (s : Set H)
    (h : Orthonormal ℝ ((↑) : s → H)) : s.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof s).countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro y hy
  refine ⟨{x | ⟪y,x⟫ ≠ 0},isOpen_ne_fun
    (continuous_const.inner continuous_id) continuous_const,?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hx'⟩
    by_contra he
    have hn : (⟨y,hy⟩ : s) ≠ ⟨x,hx'⟩ := fun hh => he (congrArg Subtype.val hh.symm)
    exact hx (h.inner_eq_zero hn)
  apply singleton_subset_iff.mpr
  have h₁ : ‖y‖ = 1 := h.1 ⟨y,hy⟩
  exact ⟨by change ⟪y,y⟫ ≠ 0; rw [real_inner_self_eq_norm_sq,h₁,one_pow]; exact one_ne_zero,hy⟩

/-- Embedding into a fixed sequence space works for finite or
infinite dimension, including the zero space. -/
theorem into_sequences [SecondCountableTopology H] :
    Nonempty (H →ₗᵢ[ℝ] ℓ²(ℕ,ℝ)) := by
  obtain ⟨s,b,hb⟩ := exists_hilbertBasis ℝ H
  have hs : Orthonormal ℝ ((↑) : s → H) := hb ▸ b.orthonormal
  let := (countable_orthogonal s hs).to_subtype
  obtain ⟨f,hf⟩ := exists_injective_nat s
  let e : HilbertBasis ℕ ℝ ℓ²(ℕ,ℝ) := .ofRepr (.refl _ _)
  let E := (e.orthonormal.comp f hf).orthogonalFamily.linearIsometry
  exact ⟨E.comp b.repr.toLinearIsometry⟩

theorem coisometry [SecondCountableTopology H] :
    ∃ A : ℓ²(ℕ,ℝ) →L[ℝ] H, A ∘L A.adjoint = 1 ∧ Function.Surjective A := by
  obtain ⟨J⟩ := into_sequences (H := H)
  refine ⟨J.toContinuousLinearMap.adjoint,by simp,fun y => ⟨J y,?_⟩⟩
  exact congrArg (fun T : H →L[ℝ] H => T y) J.adjoint_comp_self

end Energy
end Heat.Flows
