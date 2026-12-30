module

public import Heat.Flows.ShearSpatialDirection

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

lemma projects (hd : IsOpen B) (hc : IsPreconnected B) (hx : o ∈ B)
    (hr : AnalyticOnNhd ℝ r B) (hs : AnalyticOnNhd ℝ s B)
    (hg : ∀ x ∈ B, regular r s x)
    {w : Vec (Frac o)} (hw : ∀ i j, (space o).dir i (w j) = 0)
    (hn : (space o).walk w (germ (hr _ hx)) ≠ 0)
    (hm : (space o).walk w (germ (hs _ hx)) ≠ 0)
    (ht : ∀ y, (space o).fibre (germ (hr _ hx)) (germ (hs _ hx)) y = 0 →
      (space o).fibre (germ (hr _ hx)) (germ (hs _ hx)) ((space o).walk w y) = 0) :
    ∃ v, Projects B r s v := by
  obtain ⟨v,rfl⟩ := constant_vector hw
  have hn' := acts hd hx (hr _ hx) hn
  refine ⟨v,?_,hn',acts hd hx (hs _ hx) hm,?_⟩
  · obtain ⟨y,_,hy⟩ := hn'
    rintro rfl
    exact hy (map_zero _)
  intro f hf hb
  exact along_arcs hd hc hx hr hs hg hf (ht _ (horizontal (hr _ hx) (hs _ hx)
    (to_basic hd hr hs hf hx hb)))

end Spatial

end Moving
end Heat.Flows
