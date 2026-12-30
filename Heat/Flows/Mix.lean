module

public import Heat.Flows.Motion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic

def mix (f g : Scalar) (a b c : ℝ) (x : Point) : ℝ := a*f x + b*g x + c

namespace mix
variable {f g : Scalar} {a b c d e j : ℝ} {x y : Point} {B : Set Point}

lemma smooth (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (mix f g a b c) :=
  ((contDiff_const.mul hf).add (contDiff_const.mul hg)).add contDiff_const

lemma grad (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Point) :
    gradient (mix f g a b c) x = a • gradient f x + b • gradient g x :=
  grad_affine (hf.differentiable (by decide) x) (hg.differentiable (by decide) x) a b c

lemma same (hne : a*e-b*d ≠ 0) :
    mix f g a b c x = mix f g a b c y ∧ mix f g d e j x = mix f g d e j y ↔
    f x = f y ∧ g x = g y := by
  unfold mix
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · apply mul_left_cancel₀ hne
      linear_combination e*h₁-b*h₂
    · apply mul_left_cancel₀ hne
      linear_combination a*h₂-d*h₁
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]
    exact ⟨rfl,rfl⟩

lemma same_fibre (hne : a*e-b*d ≠ 0) :
    fibre (mix f g a b c) (mix f g d e j) B x = fibre f g B x := by
  ext y
  exact and_congr_right fun _ => same hne

lemma reg (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hne : a*e-b*d ≠ 0) :
    regular (mix f g a b c) (mix f g d e j) x ↔ regular f g x := by
  rw [regular_transform (grad hf hg x) (grad hf hg x),and_iff_right hne]

lemma ranks (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hne : a*e-b*d ≠ 0) :
    arcRank (mix f g a b c) (mix f g d e j) B x = arcRank f g B x ∧
    globalRank (mix f g a b c) (mix f g d e j) B x = globalRank f g B x :=
  change_ranks hne (same_fibre hne) (fun x _ => grad hf hg x) (fun x _ => grad hf hg x)

lemma test (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hne : a*e-b*d ≠ 0)
    (h : Test f g) : Test (mix f g a b c) (mix f g d e j) := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,h.opened,h.convex,fun x hx => (reg hf hg hne).mpr (h.submersion _ hx),
    fun x hx => ?_,?_⟩
  · rw [(ranks hf hg hne).1]
    exact h.small _ hx
  obtain ⟨x,hx,y,hy,hne'⟩ := h.varies
  refine ⟨x,hx,y,by rwa [same_fibre hne],fun he => hne' ?_⟩
  apply gramAction_inj hne
  rw [gram_transform (grad hf hg y) (grad hf hg y),
    gram_transform (grad hf hg x) (grad hf hg x)] at he
  exact he

end mix

end Quadratic
end Heat.Flows
