module

public import Heat.Flows.TranslationPlaneSnapshot
public import Heat.Flows.TranslationPlaneAnalytic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (Frac germ germ_zero germ_eq)
open Moving.Spatial (space)
variable {B U : Set Point} {r s f g : Scalar} {o x : Point} {I : Set ℝ} {u : ℝ → Scalar}

lemma constant (ho : IsOpen B) (hx : o ∈ B) (hr : AnalyticOnNhd ℝ r B)
    (hs : AnalyticOnNhd ℝ s B) (hf : spatial B (arcs B r s) f) :
    Null.T (germ (hr _ hx)) (germ (hs _ hx)) (germ (hf.1 _ hx)) = 0 := by
  rw [Null.tangent_germ,germ_zero]
  exact (Moving.Spatial.to_basic ho hr hs hf.1 hx (arcs_iff.mp hf.2)).flat

def Data (a b : Frac o) :=
  ∃ u v, Null.T a b u = 0 ∧ Null.T a b (Null.lap u) = 0 ∧
    Null.T a b (Null.lap (Null.lap u)) = 0 ∧
    Null.T a b (Null.lap (Null.lap (Null.lap u))) = 0 ∧ Null.T u (Null.lap u) v ≠ 0

lemma data (hr : AnalyticOnNhd ℝ r B) (hs : AnalyticOnNhd ℝ s B) (hx : o ∈ B)
    (hm : Snapshot.Marked B r s o) :
    Data (germ (hr _ hx)) (germ (hs _ hx)) := by
  obtain ⟨U,hU,ho,hy,f,hf,hi⟩ := marked hm
  have ha := hr.mono hU
  have hb := hs.mono hU
  have h₀ := hf.spatial.1 _ hy
  obtain ⟨v,hv⟩ := witness h₀ (Fiber.anaLap h₀) hi
  refine ⟨germ h₀,v,?_⟩
  rw [lap_germ,lap_germ,lap_germ]
  exact ⟨constant ho hy ha hb hf.spatial,constant ho hy ha hb hf.lap.spatial,
    constant ho hy ha hb hf.lap.lap.spatial,constant ho hy ha hb hf.lap.lap.lap.spatial,hv⟩

end Spatial

end TranslationODE
end Heat.Flows
