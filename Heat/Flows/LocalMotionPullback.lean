module

public import Heat.Flows.LocalMotionFrame
public import Heat.Flows.SixCore
public import Heat.Flows.FieldSpace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Quadratic.Motion
open Heat.Helmholtz
open scoped ContDiff

variable (R : Motion) {B U : Set Point} {f g : Scalar} {x : Point}
    {I : Set ℝ} {u : ℝ → Scalar}

open FiniteHeat
variable {D : Set Point} {E : Point → Point → Prop}

def relation (E : Point → Point → Prop) (x y : Point) := E (R.act x) (R.act y)

lemma inverse_image (hd : R.act ⁻¹' B = D) : R.rev.act ⁻¹' D = B := by
  rw [← hd]
  ext y
  simp only [mem_preimage,R.act_rev]

lemma fits (hd : R.act ⁻¹' B = D) (he : Six.Pencil.Fits B f g E) :
    Six.Pencil.Fits D (f ∘ R.act) (g ∘ R.act) (R.relation E) := by
  subst D
  refine ⟨?_,fun _ hx _ hy hv => he.upper _ hx _ hy hv⟩
  intro x hx y hy h
  exact he.lower _ hx _ hy ((R.arc_image f g hx).subset (mem_image_of_mem R.act h))

lemma solves_forward (hB : IsOpen B) (hi : IsOpen I) (hd : R.act ⁻¹' B = D)
    (hu : solves B E I u) :
    solves D (R.relation E) I (fun t => u t ∘ R.act) := by
  subst D
  exact ⟨R.classical hB hi hu.1,fun _ ht _ hx _ hy hv => hu.2 _ ht _ hx _ hy hv⟩

theorem solves_iff (hB : IsOpen B) (hi : IsOpen I) (hd : R.act ⁻¹' B = D) :
    solves B E I u ↔ solves D (R.relation E) I (fun t => u t ∘ R.act) := by
  refine ⟨R.solves_forward hB hi hd,fun hu => ?_⟩
  have ho : IsOpen D := hd ▸ hB.preimage R.cont
  have hv := R.rev.solves_forward ho hi (R.inverse_image hd) hu
  have he : R.rev.relation (R.relation E) = E := by
    funext x y
    simp only [relation,R.act_rev]
  simpa only [he,Function.comp_def,R.act_rev] using hv

lemma back (hB : IsOpen B) (hi : IsOpen I) (hd : R.act ⁻¹' B = D)
    (hu : solves D (R.relation E) I u) : solves B E I (fun t => u t ∘ R.rev.act) := by
  apply (R.solves_iff hB hi hd).mpr
  simpa only [Function.comp_def,R.rev_act] using hu

end Quadratic.Motion
end Heat.Flows
