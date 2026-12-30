module

public import Heat.Flows.PlaneCharacter
public import Mathlib.Algebra.Module.ZLattice.Basic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

section Lattices

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma integral_coordinate (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {v : V} (hv : v ≠ 0) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, ℓ v ≠ 0 ∧ ∀ y ∈ L, ∃ j : ℤ, ℓ y = (j : ℝ) := by
  let b := Module.Free.chooseBasis ℤ L
  let e := b.ofZLatticeBasis ℝ L
  have hi : ∃ i, e.repr v i ≠ 0 := by
    by_contra! he
    apply hv
    apply e.repr.injective
    ext i
    simp [he i]
  obtain ⟨i,hi⟩ := hi
  refine ⟨e.coord i,hi,?_⟩
  intro y hy
  exact ⟨b.repr ⟨y,hy⟩ i,b.ofZLatticeBasis_repr_apply ℝ L ⟨y,hy⟩ i⟩

/-- A discrete subgroup is a full lattice in its real span. -/
lemma span_lattice (L : Submodule ℤ V) [DiscreteTopology L] :
    let S := Submodule.span ℝ (L : Set V)
    let T := L.comap (S.subtype.restrictScalars ℤ)
    ∃ _ : DiscreteTopology T, IsZLattice ℝ T := by
  intro S T
  have hs (y : V) (hy : y ∈ L) : y ∈ S := Submodule.subset_span hy
  have : DiscreteTopology T := by
    apply DiscreteTopology.preimage_of_continuous_injective (L : Set V)
      S.subtype.continuous_of_finiteDimensional
    exact Subtype.val_injective
  refine ⟨this,?_⟩
  refine ⟨?_⟩
  apply Submodule.map_injective_of_injective S.subtype_injective
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype]
  have he : S.subtype '' (T : Set S) = (L : Set V) := by
    exact Set.ext fun y => ⟨by rintro ⟨z,hz,rfl⟩; exact hz,
      fun hy => ⟨⟨y,hs y hy⟩,hy,rfl⟩⟩
  rw [he]

/-- The integral covectors of a discrete period group separate
every nonzero vector, including directions outside its real span. -/
theorem separate (L : Submodule ℤ V) [DiscreteTopology L] {v : V} (hv : v ≠ 0) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, ℓ v ≠ 0 ∧ ∀ y ∈ L, ∃ j : ℤ, ℓ y = (j : ℝ) := by
  let S := Submodule.span ℝ (L : Set V)
  have hs (y : V) (hy : y ∈ L) : y ∈ S := Submodule.subset_span hy
  by_cases h : v ∈ S
  · let T := L.comap (S.subtype.restrictScalars ℤ)
    obtain ⟨_,_⟩ := span_lattice L
    obtain ⟨f,hf,hi⟩ := integral_coordinate T
      (show (⟨v,h⟩ : S) ≠ 0 from fun he => hv (congrArg Subtype.val he))
    obtain ⟨g,hg⟩ := f.exists_extend
    have he (z : S) : g z.val = f z := LinearMap.congr_fun hg z
    refine ⟨g,(he ⟨v,h⟩).trans_ne hf,?_⟩
    intro z hz
    rw [he ⟨z,hs z hz⟩]
    exact hi _ hz
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem h
  exact ⟨f,hf,fun y hy => ⟨0,(LinearMap.mem_ker.mp (hk (hs y hy))).trans Int.cast_zero.symm⟩⟩

end Lattices

end Frequencies
end Heat.Flows
