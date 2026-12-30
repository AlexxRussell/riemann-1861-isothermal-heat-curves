module

public import Heat.Flows.LocalMotionDerivative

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

lemma regular_at (hf : DifferentiableAt ℝ f (R.act x))
    (hg : DifferentiableAt ℝ g (R.act x)) :
    regular (f ∘ R.act) (g ∘ R.act) x ↔ regular f g (R.act x) := by
  unfold regular
  rw [R.grad_at hf,R.grad_at hg,ne_eq,ne_eq,← dotProduct_self_eq_zero,
    ← dotProduct_self_eq_zero (v := gradient f (R.act x) ⨯₃ gradient g (R.act x)),
    cross_dot_cross,cross_dot_cross]
  simp only [R.scalar]

lemma arc_image (f g : Scalar) (hx : R.act x ∈ B) :
    R.act '' arc (f ∘ R.act) (g ∘ R.act) (R.act ⁻¹' B) x = arc f g B (R.act x) :=
  R.arcs _ _ (self_mem_fibre hx f g)

lemma arc_rank (h : Snapshot.Chart B f g) (hx : R.act x ∈ B) :
    arcRank (f ∘ R.act) (g ∘ R.act) (R.act ⁻¹' B) x = arcRank f g B (R.act x) := by
  let C := arc (f ∘ R.act) (g ∘ R.act) (R.act ⁻¹' B) x
  have he : (gram (f ∘ R.act) (g ∘ R.act)) '' C = (gram f g ∘ R.act) '' C := by
    apply image_congr
    intro y hy
    have hb : R.act y ∈ B := (on_arc hy).1
    simp only [gram,Function.comp_apply,R.grad_at ((h.left _ hb).differentiableAt (by decide)),
      R.grad_at ((h.right _ hb).differentiableAt (by decide)),R.scalar]
  have hh := he.trans (image_image (gram f g) R.act C).symm
  unfold C at hh
  rw [R.arc_image f g hx] at hh
  exact congrArg (fun S => 1 + Module.finrank ℝ (vectorSpan ℝ S)) hh

lemma span_at (h : CaloricOn B I u) (hx : R.act x ∈ B) (hs : Spanning u I (R.act x)) :
    Spanning (fun t => u t ∘ R.act) I x := by
  let W := (fun t => gradient (u t) (R.act x)) '' I
  have he : (fun t => gradient (u t ∘ R.act) x) '' I = R.transport.toLinearMap '' W := by
    unfold W
    rw [image_image]
    exact image_congr fun t ht => R.grad_at ((h t ht _ hx).1.differentiableAt (by decide))
  unfold Spanning
  rw [he,← Submodule.map_span,R.transport.finrank_map_eq]
  exact hs

end Quadratic.Motion
end Heat.Flows
