module

public import Heat.Flows.FlatCenter

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

abbrev lead (a k l m n : ℝ) := poly a 0 0 0 k 0 l m n

variable {a i b c d e f k l m n u v w : ℝ}

lemma translate_pair (a k l m n i b c d e f u v w x y : ℝ) :
    ∃ U V W : ℝ, Move (lead a k l m n) (poly i b c d e f u v w)
      (lead a k (l+a*x) (m+k*y) n) (poly i b c d e f U V W) := by
  refine ⟨u+i*x+b*y,v+b*x+e*y,w+c*x+d*y,
    .mk (Motion.shift ![x,y,0]) 1 0 (-(a*x^2+k*y^2+2*l*x+2*m*y)) 0 1
      (-(i*x^2+2*b*x*y+e*y^2+2*u*x+2*v*y)) (by norm_num) (fun p => ?_) (fun p => ?_)⟩ <;>
    simp [Motion.shift_act,lead,poly] <;> ring

lemma normalize_pair (ha : a ≠ 0) (k m n i b c d e f u v w : ℝ) :
    Move (lead a k 0 m n) (poly i b c d e f u v w)
      (X (k/a) (m/a) (n/a)) (Y b c d (e-i*(k/a)) f u (v-i*(m/a)) (w-i*(n/a))) := by
  refine .target (1/a) 0 0 (-i/a) 1 0 (by simp [ha]) (fun p => ?_) (fun p => ?_) <;>
    simp [lead,X,Y,poly] <;> field_simp
  ring


theorem rank_single (h : Test (lead a 0 l m n) (poly i b c d e f u v w)) (ha : a ≠ 0) :
    Listed (lead a 0 l m n) (poly i b c d e f u v w) := by
  obtain ⟨U,V,W,ht⟩ := translate_pair a 0 l m n i b c d e f u v w (-l/a) 0
  rw [show l+a*(-l/a) = 0 by field_simp; ring,zero_mul,add_zero] at ht
  have hm := ht.trans (normalize_pair ha 0 m n i b c d e f U V W)
  rw [zero_div] at hm
  exact hm.back (rank_one (hm.test poly_smooth poly_smooth h))

lemma center_pair (ha : a ≠ 0) (hk : k ≠ 0) (l m n i b c d e f u v w : ℝ) :
    ∃ U V W : ℝ, Move (lead a k l m n) (poly i b c d e f u v w)
      (X (k/a) 0 (n/a)) (Y b c d (e-i*(k/a)) f U V W) := by
  obtain ⟨U,V,W,ht⟩ := translate_pair a k l m n i b c d e f u v w (-l/a) (-m/k)
  rw [show l+a*(-l/a) = 0 by field_simp; ring,show m+k*(-m/k) = 0 by field_simp; ring] at ht
  have hm := ht.trans (normalize_pair ha k 0 n i b c d e f U V W)
  rw [zero_div] at hm
  exact ⟨_,_,_,hm⟩

theorem flat_first (h : Test (lead a k l m 0) (poly i b 0 0 e 0 u v w)) :
    Listed (lead a k l m 0) (poly i b 0 0 e 0 u v w) := by
  by_cases ha : a = 0
  · subst a
    by_cases hk : k = 0
    · subst k
      exact affine_left h
    have hm : Move (lead 0 k l m 0) (poly i b 0 0 e 0 u v w)
        (lead k 0 m l 0) (poly e b 0 0 i 0 v u w) := by
      refine .source flipXY (fun p => ?_) (fun p => ?_) <;> simp [flipXY_act,lead,poly] <;> ring
    exact hm.back (rank_single (hm.test poly_smooth poly_smooth h) hk)
  by_cases hk : k = 0
  · subst k
    exact rank_single h ha
  obtain ⟨U,V,W,hm⟩ := center_pair ha hk l m 0 i b 0 0 e 0 u v w
  rw [zero_div] at hm
  exact hm.back (flat_central (hm.test poly_smooth poly_smooth h) (div_ne_zero hk ha))

end Quadratic.Axis
end Heat.Flows
