module

public import Heat.Flows.ShearMotionData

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

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable (R : Motion) (h : LineChart B r s A vertical W V)

include h in
lemma transport (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
    (hn : ∀ x ∈ B, ¬ Depends r (speed r) x) (hc : IsPreconnected B)
    (hv : Projects B r s v) (he : R.O *ᵥ Motion.north = v) :
    ∃ a b, Directed (R.act ⁻¹' B) (r ∘ R.act) (s ∘ R.act) A W V a b := by
  obtain ⟨a,b,ha,hb,hr,hs⟩ := Projects.generators h ho hc hv
  refine ⟨a,b,rotate R h,fun _ hx => preserves R h ho hx,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ hx hd => hn _ hx (transnormal R (h.first _ hx) hd)
  · rintro _ ⟨x,hx,rfl⟩
    exact ha _ (mem_image_of_mem r (show R.act x ∈ B from hx))
  · rintro _ ⟨x,hx,rfl⟩
    exact hb _ (mem_image_of_mem s (show R.act x ∈ B from hx))
  · exact fun _ hx => (axis R (h.first _ hx) he).trans (hr _ hx)
  · exact fun _ hx => (axis R (h.second _ hx) he).trans (hs _ hx)
  obtain ⟨x,hx,h₁,h₂⟩ := common h hc hv
  refine ⟨R.rev.act x,by rwa [mem_preimage,R.act_rev],?_⟩
  simp only [Function.comp_apply,R.act_rev,← hr _ hx,← hs _ hx]
  exact ⟨h₁,h₂⟩

end Directed

end Spatial
end Moving
end Heat.Flows
