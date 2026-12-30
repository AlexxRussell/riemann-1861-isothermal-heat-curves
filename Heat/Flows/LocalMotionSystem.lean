module

public import Heat.Flows.LocalMotionClassical
public import Heat.Flows.LocalMotionArcs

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

lemma preconnected (h : IsPreconnected B) : IsPreconnected (R.act ⁻¹' B) := by
  have he : R.act ⁻¹' B = R.rev.act '' B := by
    ext x
    exact ⟨fun hx => ⟨R.act x,hx,R.rev_act x⟩, by
      rintro ⟨y,hy,rfl⟩; rwa [mem_preimage,R.act_rev]⟩
  rw [he]
  exact h.image _ R.rev.cont.continuousOn

theorem chart (h : Snapshot.Chart B f g) :
    Snapshot.Chart (R.act ⁻¹' B) (f ∘ R.act) (g ∘ R.act) :=
  ⟨h.dom.preimage R.cont,fun x hx => (h.left _ hx).comp x R.smooth.contDiffAt,
    fun x hx => (h.right _ hx).comp x R.smooth.contDiffAt,fun _ hx =>
    (R.regular_at ((h.left _ hx).differentiableAt (by decide))
      ((h.right _ hx).differentiableAt (by decide))).mpr (h.reg _ hx)⟩

theorem system (h : Snapshot.System B I f g u) :
    Snapshot.System (R.act ⁻¹' B) I (f ∘ R.act) (g ∘ R.act) (fun t => u t ∘ R.act) := by
  refine ⟨R.chart h.toChart,R.preconnected h.conn,h.time,R.classical h.dom h.time h.heat,
    ?_,fun _ hx => R.span_at h.heat.heat hx (h.spans _ hx)⟩
  intro t ht p hp y hy z hz
  have h₀ := R.arc_image f g (show R.act p ∈ B from hp)
  exact h.basic t ht _ hp _ (h₀.subset (mem_image_of_mem R.act hy))
    _ (h₀.subset (mem_image_of_mem R.act hz))

end Quadratic.Motion
end Heat.Flows
