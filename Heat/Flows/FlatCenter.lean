module

public import Heat.Flows.AffineCase

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

variable {k b e u v w : ℝ}

lemma flat_shifts (hk : k ≠ 0) (he : e ≠ 0) (hw : w ≠ 0) :
    Listed (X k 0 0) (Y 0 0 0 e 0 0 0 w) := by
  refine Move.finish ?_ (Nine.shifts (-k*w/e) (w/e)
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk) hw) he) (div_ne_zero hw he))
  refine .target 1 (-k/e) 0 0 (1/e) 0 (by simp [he]) (fun p => ?_) (fun p => ?_) <;>
    simp [Q.x,Q.y,X,Y,poly] <;> field_simp
  ring

lemma harmonic_ne (hk : k ≠ 0) : Listed (H.x k) (H.y k) := by
  rcases lt_or_gt_of_ne hk with h|h
  · refine Move.finish ?_ (Nine.harmonic (-k) (neg_pos.mpr h))
    refine .mk flipXY 1 0 0 0 (-1) 0 (by norm_num) (fun p => ?_) (fun p => ?_) <;>
      simp [H.x,H.y,flipXY_act] <;> ring
  exact (Move.refl _ _).finish (.harmonic k h)

lemma flat_harmonic (hb : b ≠ 0) (hw : w ≠ 0) :
    Listed (X (-1) 0 0) (Y b 0 0 0 0 0 0 w) := by
  let r := √(1/2:ℝ)
  have hr : 2*r^2 = 1 := by unfold r; rw [sq_sqrt (by norm_num)]; norm_num
  let k := b/(2*w)
  have hn : k ≠ 0 := div_ne_zero hb (by positivity)
  refine Move.back ?_ (harmonic_ne hn)
  refine .mk (diagonalFrame r 0 hr) 0 (1/(2*w)) 0 k 0 0
    (by simp [hw,hn]) (fun p => ?_) (fun p => ?_)
  · rw [diagonalFrame_act]
    simp [H.x,Y,poly,k]
    field_simp
    linear_combination -b*(p 0^2-p 1^2)*hr
  rw [diagonalFrame_act]
  simp [H.y,X]
  linear_combination -2*k*p 0*p 1*hr

lemma flat_linear (h : PairTest k 0 0 0 0 0 0 0 u v w) :
    Listed (X k 0 0) (Y 0 0 0 0 0 u v w) := by
  apply (Move.flip _ _).back
  have hx : X k 0 0 = poly 1 0 0 0 k 0 0 0 0 :=
    (x_form _ _ _).symm.trans (form_poly ..)
  have hh := (Move.flip _ _).test x_smooth poly_smooth h
  rw [hx] at hh ⊢
  exact affine_left hh

lemma flat_circle (h : PairTest 1 0 0 0 0 0 e 0 u v w) :
    Listed (X 1 0 0) (Y 0 0 0 e 0 u v w) := by
  by_cases he : e = 0
  · subst e
    exact flat_linear h
  have hw := h.uses_last
  obtain ⟨rfl,rfl⟩ := circle_flat h.system hw he
  exact flat_shifts one_ne_zero he hw

theorem flat_central (h : PairTest k 0 0 b 0 0 e 0 u v w) (hk : k ≠ 0) :
    Listed (X k 0 0) (Y b 0 0 e 0 u v w) := by
  by_cases hi : k = 1
  · subst k
    obtain ⟨r,s,hr,he⟩ := plane_angle 0 b e
    let a := 2*b*r*s+e*s^2
    have hm : Move (X 1 0 0) (Y b 0 0 e 0 u v w) (X 1 0 0)
        (Y 0 0 0 (e*r^2-2*b*r*s-a) 0 (u*r+v*s) (v*r-u*s) w) := by
      refine .mk (spin r s hr) 1 0 0 (-a) 1 0 (by norm_num) (fun p => ?_) (fun p => ?_)
      · simp [X,spin_act]
        linear_combination -(p 0^2+p 1^2)*hr
      simp [spin_act,X,Y,poly]
      unfold a
      linear_combination -2*p 0*p 1*he+(2*b*r*s+e*s^2)*(p 0^2+p 1^2)*hr
    exact hm.back (flat_circle (hm.test x_smooth poly_smooth h))
  have hw := h.uses_last
  obtain ⟨rfl,rfl,(rfl|⟨rfl,rfl⟩)⟩ := common_reduction h.system hw hk hi
  · by_cases he : e = 0
    · subst e
      exact flat_linear h
    exact flat_shifts hk he hw
  by_cases hb : b = 0
  · subst b
    exact flat_linear h
  exact flat_harmonic hb hw

end Quadratic.Axis
end Heat.Flows
