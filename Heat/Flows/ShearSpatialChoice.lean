module

public import Heat.Flows.ShearSpatialTangent

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

lemma cyclic_germ (hr : AnalyticOnNhd ℝ r B) (hs : AnalyticOnNhd ℝ s B)
    (hx : o ∈ B) (hrg : regular r s o) (hm : Snapshot.Marked B r s o) :
    let a := germ (hr _ hx)
    let b := germ (hs _ hx)
    ∃ x, (∀ n : ℕ, (space o).fibre a b ((space o).lap^[n] x) = 0) ∧
      (space o).determinant a b x ((space o).lap x) ≠ 0 := by
  obtain ⟨U,hu,ho,hy,f,hf,hi⟩ := TranslationODE.Spatial.marked hm
  have ha := hr.mono hu
  have hb := hs.mono hu
  have h₀ := hf.spatial.1 _ hy
  refine ⟨germ h₀,iterate_germ ho hy ha hb hf,?_⟩
  rw [laplacian_germ]
  exact determinant (hr _ hx) (hs _ hx) h₀ (Fiber.anaLap h₀) hrg hi
    (to_basic ho ha hb hf.spatial.1 hy (arcs_iff.mp hf.spatial.2)).flat.self_of_nhds
    (to_basic ho ha hb hf.lap.spatial.1 hy (arcs_iff.mp hf.lap.spatial.2)).flat.self_of_nhds

end Spatial

end Moving
end Heat.Flows
