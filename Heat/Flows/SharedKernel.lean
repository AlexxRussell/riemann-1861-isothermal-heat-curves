module

public import Heat.Flows.CenterPair

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

variable {a i b c d e f j k l m n u v w : ℝ}

/-- Diagonalize the first planar part, keeping the common null line fixed. -/
lemma planar (h : Test (poly a b 0 0 k 0 l m 0) (poly i j 0 0 e 0 u v w)) :
    Listed (poly a b 0 0 k 0 l m 0) (poly i j 0 0 e 0 u v w) := by
  obtain ⟨r,s,hr,he⟩ := plane_angle a b k
  have hm : Move (poly a b 0 0 k 0 l m 0) (poly i j 0 0 e 0 u v w)
      (lead (a*r^2+2*b*r*s+k*s^2) (a*s^2-2*b*r*s+k*r^2) (l*r+m*s) (m*r-l*s) 0)
      (poly (i*r^2+2*j*r*s+e*s^2) (j*(r^2-s^2)+(e-i)*r*s) 0 0
        (i*s^2-2*j*r*s+e*r^2) 0 (u*r+v*s) (v*r-u*s) w) := by
    refine .source (spin r s hr) (fun p => ?_) (fun p => ?_)
    · simp [lead,poly,spin_act]
      linear_combination -2*p 0*p 1*he
    simp [poly,spin_act]
    ring
  exact hm.back (flat_first (hm.test poly_smooth poly_smooth h))

theorem PairTest.shared_kernel (h : PairTest k 0 n b 0 0 e 0 u v w) (hk : k ≠ 0) :
    Listed (X k 0 n) (Y b 0 0 e 0 u v w) := by
  by_cases hn : n = 0
  · subst n
    exact flat_central h hk
  have hm : Move (X k 0 n) (Y b 0 0 e 0 u v w)
      (poly w (-n*b) 0 0 (w*k-n*e) 0 (-n*u) (-n*v) 0)
      (poly 1 0 0 0 k 0 0 0 n) := by
    refine .target w (-n) 0 1 0 0 (by simp [hn]) (fun p => ?_) (fun p => ?_) <;>
      simp [X,Y,poly]
    ring
  exact hm.back (planar (hm.test x_smooth poly_smooth h))


theorem PairTest.two_signs (h : PairTest k 0 n b c d e f u v w)
    (hk : k ≠ 0) (hk' : k ≠ 1) :
    Listed (X k 0 n) (Y b c d e f u v w) := by
  by_cases hf : f = 0
  · subst f
    obtain ⟨rfl,rfl⟩ := h.system.no_kernel_mixing hk hk'
    exact h.shared_kernel hk
  exact h.indefinite hk hk' hf

theorem sorted (h : Test (lead a k l m n) (poly i b c d e f u v w)) (hs : a*k ≤ 0) :
    Listed (lead a k l m n) (poly i b c d e f u v w) := by
  by_cases ha : a = 0
  · subst a
    by_cases hk : k = 0
    · subst k
      exact affine_left h
    have hm : Move (lead 0 k l m n) (poly i b c d e f u v w)
        (lead k 0 m l n) (poly e b d c i f v u w) := by
      refine .source flipXY (fun p => ?_) (fun p => ?_) <;> simp [flipXY_act,lead,poly] <;> ring
    exact hm.back (rank_single (hm.test poly_smooth poly_smooth h) hk)
  by_cases hk : k = 0
  · subst k
    exact rank_single h ha
  have hi : k/a ≠ 1 := by
    intro hh
    have hka := (div_eq_one_iff_eq ha).mp hh
    rw [hka,← sq] at hs
    exact (sq_pos_of_ne_zero ha).not_ge hs
  obtain ⟨U,V,W,hm⟩ := center_pair ha hk l m n i b c d e f u v w
  exact hm.back (PairTest.two_signs (hm.test poly_smooth poly_smooth h) (div_ne_zero hk ha) hi)

end Quadratic.Axis
end Heat.Flows
