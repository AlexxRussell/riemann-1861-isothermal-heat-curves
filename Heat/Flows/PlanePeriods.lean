module

public import Heat.Flows.PlaneLattice
public import Mathlib.LinearAlgebra.Matrix.Dual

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

theorem projected (M : Point →ₗ[ℝ] V) (L : Submodule ℤ V) [DiscreteTopology L]
    (he : ∀ x ∈ B, ∀ y ∈ B, E x y → M x - M y ∈ L)
    (hd : M d ≠ 0) :
    ∃ w, character B E w ∧ w ⬝ᵥ d ≠ 0 := by
  obtain ⟨ℓ,hℓ,hz⟩ := separate L hd
  obtain ⟨w,hw⟩ := (dotProductEquiv ℝ (Fin 3)).surjective ((2*π) • (ℓ.comp M))
  have hh (x : Point) : w ⬝ᵥ x = 2*π * ℓ (M x) := LinearMap.congr_fun hw x
  refine ⟨w,?_,by rw [hh]; exact mul_ne_zero (by positivity) hℓ⟩
  intro x hx y hy hxy
  obtain ⟨n,hn⟩ := hz _ (he x hx y hy hxy)
  rw [map_sub] at hn
  refine ⟨n,?_⟩
  rw [hh,hh,←hn]
  ring

theorem periodic (M : Point →ₗ[ℝ] V) (L : Submodule ℤ V) [DiscreteTopology L]
    (he : ∀ x ∈ B, ∀ y ∈ B, E x y → M x - M y ∈ L)
    (ho : IsOpen B) (hx : x ∈ B) (hi : IsOpen I) (ht : I.Nonempty) (hd : M d ≠ 0) :
    ¬ FiniteDimensional ℝ (traces B E I x d) := by
  obtain ⟨_,hw,hv⟩ := projected M L he hd
  exact hw.infinite ho hx hi ht hv

end

lemma transverse {r : Point} (hw : w ≠ 0) (ha : Kills B w 0 a) (hb : Kills B w 0 b)
    (hx : x ∈ B) (hd : direction a b x r) : w ⨯₃ r ≠ 0 := by
  intro he
  obtain ⟨s,rfl⟩ := parallel he hw
  have h₁ : w ⬝ᵥ gradient a x = 0 := by simpa [motion] using ha x hx
  have h₂ : w ⬝ᵥ gradient b x = 0 := by simpa [motion] using hb x hx
  exact hd.elim (fun hh => hh (by rw [dotProduct_smul,dotProduct_comm,h₁,smul_zero]))
    (fun hh => hh (by rw [dotProduct_smul,dotProduct_comm,h₂,smul_zero]))

theorem translation_rank (hw : w ≠ 0) (ha : Kills B w 0 a) (hb : Kills B w 0 b)
    (L : Submodule ℤ Point) [DiscreteTopology L]
    (he : ∀ x ∈ B, ∀ y ∈ B, fibres a b x y → w ⨯₃ (x-y) ∈ L)
    (ho : IsOpen B) (hx : x ∈ B) (hi : IsOpen I) (ht : I.Nonempty) (hd : direction a b x d) :
    ¬ FiniteDimensional ℝ (traces B (fibres a b) I x d) :=
  periodic (crossProduct w) L (fun u hu v hv h => by rw [←map_sub]; exact he u hu v hv h)
    ho hx hi ht (transverse hw ha hb hx hd)

end Frequencies
end Heat.Flows
