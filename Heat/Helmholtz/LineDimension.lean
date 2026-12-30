module

public import Heat.Helmholtz.LineSpace

@[expose] public section

/-! The dimension bound uses only the homogeneous trace and the three principal rows. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Fiber (Scaled)

variable {p u v t : Point} {q : ℝ} {a b : germs p}
  {H V : Fin 3 → germs p} {A : Fin 3 × Fin 3 → germs p}

lemma read_iff (h : Scaled u v t q) (hv : along u v (ev ∘ V) ≠ 0)
    (hp : transverse u v a b) (hh : H ∈ admissible (tensor (row a b) V)) :
    linearRead u v t (tensor (row a b) V) H = 0 ↔ ∀ i, H i ∈ vanish p 4 := by
  obtain ⟨hd,h₀,h₁,h₂⟩ := mem_admissible.mp hh
  exact ⟨read_zero h hd hv hp h₀ h₁ h₂,read_four u v t _⟩

def reducedRead (u v t : Point) (A : Fin 3 × Fin 3 → germs p) :
    admissible A →ₗ[ℝ] Coords := (linearRead u v t A).comp (admissible A).subtype

theorem kernel (h : Scaled u v t q) (hv : along u v (ev ∘ V) ≠ 0)
    (hp : transverse u v a b) :
    LinearMap.ker (reducedRead u v t (tensor (row a b) V)) = invisible (tensor (row a b) V) := by
  ext G
  exact read_iff h hv hp G.property

theorem dimension (h : Scaled u v t q) (hv : along u v (ev ∘ V) ≠ 0) (hp : transverse u v a b) :
    FiniteDimensional ℝ (Residual (tensor (row a b) V)) ∧
      Module.finrank ℝ (Residual (tensor (row a b) V)) ≤ 12 := by
  unfold Residual
  rw [← kernel h hv hp]
  let L := reducedRead u v t (tensor (row a b) V)
  let J := (LinearMap.range L).subtype.comp L.quotKerEquivRange.toLinearMap
  have hj : Function.Injective J :=
    (LinearMap.range L).subtype_injective.comp L.quotKerEquivRange.injective
  exact ⟨FiniteDimensional.of_injective J hj,dim_coords ▸ LinearMap.finrank_le_finrank_of_injective hj⟩

end Heat.Helmholtz.Line
