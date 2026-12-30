module

public import Heat.Flows.Mix

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic

/-- One rigid change of spatial coordinates and one invertible
affine change of the labels. The order is immaterial. -/
inductive Move (f g h i : Scalar) : Prop
  | mk (R : Motion) (a b c d e j : ℝ) (det : a*e-b*d ≠ 0)
      (one : ∀ x, h x = a*f (R.act x) + b*g (R.act x) + c)
      (two : ∀ x, i x = d*f (R.act x) + e*g (R.act x) + j) : Move f g h i

def Listed (f g : Scalar) : Prop := ∃ h i, Move f g h i ∧ Nine h i

variable {f g h i u v : Scalar}

namespace Move

theorem trans (h₁ : Move f g h i) (h₂ : Move h i u v) : Move f g u v := by
  obtain ⟨R,a,b,c,d,e,j,hn,hx,hy⟩ := h₁
  obtain ⟨S,r,s,t,p,q,m,hk,hu,hv⟩ := h₂
  refine .mk (R.comp S) (r*a+s*d) (r*b+s*e) (r*c+s*j+t) (p*a+q*d) (p*b+q*e)
    (p*c+q*j+m) ?_ (fun x => ?_) (fun x => ?_)
  · convert mul_ne_zero hk hn using 1
    ring
  · rw [Motion.comp_act,hu,hx,hy]
    ring
  · rw [Motion.comp_act,hv,hx,hy]
    ring

theorem target (a b c d e j : ℝ) (hn : a*e-b*d ≠ 0)
    (hx : ∀ x, h x = a*f x+b*g x+c) (hy : ∀ x, i x = d*f x+e*g x+j) : Move f g h i := by
  refine .mk (Motion.shift 0) a b c d e j hn ?_ ?_
  · simpa only [Motion.shift_act,add_zero] using hx
  · simpa only [Motion.shift_act,add_zero] using hy

theorem source (R : Motion) (hx : ∀ x, h x = f (R.act x)) (hy : ∀ x, i x = g (R.act x)) :
    Move f g h i := by
  refine .mk R 1 0 0 0 1 0 (by norm_num) ?_ ?_ <;> simp [hx,hy]

theorem refl (f g : Scalar) : Move f g f g :=
  source (Motion.shift 0) (by simp [Motion.shift_act]) (by simp [Motion.shift_act])

theorem flip (f g : Scalar) : Move f g g f :=
  target 0 1 0 1 0 0 (by norm_num) (by simp) (by simp)

theorem test (r : Move f g h i) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ht : Test f g) : Test h i := by
  obtain ⟨R,a,b,c,d,e,j,hn,hx,hy⟩ := r
  rw [funext hx,funext hy]
  exact mix.test (hf.comp R.smooth) (hg.comp R.smooth) hn (R.test hf hg ht)

theorem back (r : Move f g h i) (h' : Listed h i) : Listed f g := by
  obtain ⟨a,b,hm,hn⟩ := h'
  exact ⟨a,b,r.trans hm,hn⟩

theorem finish (r : Move f g h i) (h' : Nine h i) : Listed f g := ⟨h,i,r,h'⟩

end Move


theorem Listed.ranks (hl : Listed f g) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {B : Set Point} (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ x ∈ B, regular f g x) {x : Point} (hx : x ∈ B) : TwoRanks f g B x := by
  obtain ⟨u,v,⟨R,a,b,c,d,e,j,hn,h₁,h₂⟩,hm⟩ := hl
  have h₁' : u = mix (f ∘ R.act) (g ∘ R.act) a b c := funext h₁
  have h₂' : v = mix (f ∘ R.act) (g ∘ R.act) d e j := funext h₂
  subst u v
  have hF := hf.comp R.smooth
  have hG := hg.comp R.smooth
  have hy : R.act (R.rev.act x) ∈ B := by rwa [R.act_rev]
  have h := hm.ranks (ho.preimage R.cont) (R.convex hc).isPreconnected
    (fun y h => (mix.reg hF hG hn).mpr ((R.regular_iff hf hg y).mpr (hr _ h)))
    (z := R.rev.act x) hy
  unfold TwoRanks at h
  rw [(mix.ranks hF hG hn).1,(mix.ranks hF hG hn).2,
    (R.ranks hf hg _ hy).1,(R.ranks hf hg _ hy).2,R.act_rev] at h
  exact h

end Quadratic
end Heat.Flows
