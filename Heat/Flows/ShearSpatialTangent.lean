module

public import Heat.Flows.ShearSpatialAlgebra
public import Heat.Flows.TranslationPlaneSolution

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

lemma iterate_germ (hd : IsOpen B) (hx : o ∈ B)
    (hr : AnalyticOnNhd ℝ r B) (hs : AnalyticOnNhd ℝ s B)
    (hf : FiniteHeat.stable B (arcs B r s) f) (n : ℕ) :
    (space o).fibre (germ (hr _ hx)) (germ (hs _ hx))
      ((space o).lap^[n] (germ (hf.spatial.1 _ hx))) = 0 := by
  induction n generalizing f with
  | zero =>
    rw [fibre]
    exact TranslationODE.Spatial.constant hd hx hr hs hf.spatial
  | succ n ih =>
    rw [Function.iterate_succ_apply,laplacian_germ]
    exact ih hf.lap

end Spatial

end Moving
end Heat.Flows
