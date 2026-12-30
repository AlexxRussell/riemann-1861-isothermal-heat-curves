module

public import Heat.Flows.WaveSeparation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma fractional (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {v : V} (hv : v ∉ L) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, (∀ m : ℤ, ℓ v ≠ (m:ℝ)) ∧ ∀ y ∈ L, ∃ j : ℤ, ℓ y = (j : ℝ) := by
  let b := Module.Free.chooseBasis ℤ L
  let e := b.ofZLatticeBasis ℝ L
  have hi : ∃ i, ∀ m : ℤ, e.repr v i ≠ (m:ℝ) := by
    by_contra! he
    apply hv
    rw [←e.sum_repr v]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨m,hm⟩ := he i
    rw [hm,Int.cast_smul_eq_zsmul]
    exact L.smul_mem m (by simp [e])
  obtain ⟨i,hi⟩ := hi
  exact ⟨e.coord i,hi,fun y hy => ⟨b.repr ⟨y,hy⟩ i,b.ofZLatticeBasis_repr_apply ℝ L ⟨y,hy⟩ i⟩⟩

theorem mod_lattice (L : Submodule ℤ V) [DiscreteTopology L] {v : V} (hv : v ∉ L) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, (∀ m : ℤ, ℓ v ≠ (m:ℝ)) ∧ ∀ y ∈ L, ∃ j : ℤ, ℓ y = (j : ℝ) := by
  let S := Submodule.span ℝ (L : Set V)
  have hs (y : V) (hy : y ∈ L) : y ∈ S := Submodule.subset_span hy
  by_cases h : v ∈ S
  · let T := L.comap (S.subtype.restrictScalars ℤ)
    obtain ⟨_,_⟩ := span_lattice L
    obtain ⟨f,hf,hi⟩ := fractional T (show (⟨v,h⟩ : S) ∉ T from hv)
    obtain ⟨g,hg⟩ := f.exists_extend
    have he (z : S) : g z.val = f z := LinearMap.congr_fun hg z
    refine ⟨g,fun m => (he ⟨v,h⟩).trans_ne (hf m),?_⟩
    intro z hz
    rw [he ⟨z,hs z hz⟩]
    exact hi _ hz
  obtain ⟨f,hf,hk⟩ := LinearMap.exists_extend_of_notMem (0 : S →ₗ[ℝ] ℝ) h (1/2)
  refine ⟨f,?_,fun z hz => ⟨0,(LinearMap.congr_fun hf ⟨z,hs z hz⟩).trans Int.cast_zero.symm⟩⟩
  intro m hm
  have hh : (2:ℤ) * m = 1 := by exact_mod_cast (show 2*(m:ℝ) = 1 by linarith)
  omega

end


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V}

def dual (L : Submodule ℤ V) : AddSubgroup (V →ₗ[ℝ] ℝ) where
  carrier := {f | ∀ x ∈ L, ∃ n : ℤ, f x = n * (2*π)}
  zero_mem' _ _ := ⟨0,by simp⟩
  add_mem' := by
    intro f g hf hg x hx
    obtain ⟨m,hm⟩ := hf x hx
    obtain ⟨n,hn⟩ := hg x hx
    exact ⟨m+n,by simp [hm,hn,add_mul]⟩
  neg_mem' := by
    intro f hf x hx
    obtain ⟨m,hm⟩ := hf x hx
    exact ⟨-m,by simp [hm]⟩

def scale (L : Submodule ℤ V) (f : V →ₗ[ℝ] ℝ)
    (hf : ∀ y ∈ L, ∃ j : ℤ, f y = (j:ℝ)) : dual L :=
  ⟨(2*π) • f,by
    intro y hy
    obtain ⟨j,hj⟩ := hf y hy
    exact ⟨j,by simp [hj,mul_comm]⟩⟩

theorem detect_vector [DiscreteTopology L] {v : V} (hv : v ≠ 0) :
    ∃ k : dual L, k.val v ≠ 0 := by
  obtain ⟨f,hf,hh⟩ := separate L hv
  exact ⟨scale L f hh,mul_ne_zero (by positivity : (2:ℝ)*π ≠ 0) hf⟩

theorem detect_position [DiscreteTopology L] {v u : V} (hv : v - u ∉ L) :
    ∃ k : dual L, phase (k.val v) ≠ phase (k.val u) := by
  obtain ⟨f,hf,hh⟩ := mod_lattice L hv
  refine ⟨scale L f hh,fun he => ?_⟩
  obtain ⟨n,hn⟩ := phase_eq he
  apply hf n
  apply mul_left_cancel₀ (by positivity : (2:ℝ)*π ≠ 0)
  rw [map_sub,mul_sub,mul_comm _ (n:ℝ)]
  exact hn

end Frequencies
end Heat.Flows
