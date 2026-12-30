module

public import Heat.Flows.PlaneConverse
public import Heat.Flows.Spin
public import Heat.Flows.TransverseCheck

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

variable {m n b c e f u v w : ℝ}

lemma rank_one_flip (m n b c e f u v w : ℝ) :
    Move (X 0 m n) (Y b c 0 e f u v w) (X 0 n m) (Y c b 0 f e u w v) := by
  apply Move.source flipYZ
  · intro p
    rw [flipYZ_act]
    simp only [X,Matrix.cons_val]
    ring
  intro p
  rw [flipYZ_act]
  simp only [Y,poly,Matrix.cons_val]
  ring

lemma normalize_sphere (v w : ℝ) (he : e ≠ 0) (hm : m ≠ 0 ∨ n ≠ 0) :
    Listed (X 0 m n) (Y 0 0 0 e e 0 v w) := by
  obtain ⟨r,s,t,h,ht,rfl,rfl⟩ := direction hm
  let R := turn r s h ![0,-v/e,-w/e]
  refine Move.finish ?_ (Nine.sphere t ht.ne')
  refine .mk R 1 0 (2*t*(r*v+s*w)/e) 0 (1/e) ((v^2+w^2)/e^2)
    (by simp [he]) (fun p => ?_) (fun p => ?_)
  · unfold R
    rw [turn_act]
    simp only [X,S.x,Matrix.cons_val,zero_mul,one_mul,add_zero]
    field_simp
    linear_combination -2*t*p 1*e*h
  unfold R
  rw [turn_act]
  simp only [Y,poly,S.y,Matrix.cons_val,zero_mul,mul_zero,zero_add,add_zero]
  field_simp
  linear_combination -(p 1^2+p 2^2)*e^2*h

lemma normalize_shift (v : ℝ) (he : e ≠ 0) (hn : n ≠ 0) (hw : w ≠ 0) :
    Listed (X 0 0 n) (Y 0 0 0 e 0 0 v w) := by
  refine Move.finish ?_ (Nine.shifts n (w/e) hn (div_ne_zero hw he))
  refine .mk (Motion.shift ![0,-v/e,0]) 1 0 0 0 (1/e) (v^2/e^2)
    (by simp [he]) (fun p => ?_) (fun p => ?_)
  · simp [Motion.shift_act,X,Q.x]
  rw [Motion.shift_act]
  simp only [Y,poly,Q.y,Matrix.cons_val,Pi.add_apply,zero_mul,mul_zero,zero_add,add_zero]
  field_simp
  ring

lemma normalize_square (m v : ℝ) (he : e ≠ 0) (hn : n ≠ 0) :
    Listed (X 0 m n) (Y 0 0 0 e 0 0 v 0) := by
  refine Move.finish ?_ (Nine.plane₂ true 0 (2*m) 0 n hn)
  refine .mk ((Motion.shift ![0,-v/e,0]).comp flipXY) 0 (1/e) (v^2/e^2)
    1 0 (2*m*v/e) (by simp [he]) (fun p => ?_) (fun p => ?_)
  · rw [Motion.comp_act,Motion.shift_act,flipXY_act]
    simp [Y,poly,P.first,P.squared]
    field_simp
    ring
  rw [Motion.comp_act,Motion.shift_act,flipXY_act]
  simp [X,P.second,P.parab,P.phi]
  field_simp
  ring

lemma normalize_linear (m n : ℝ) (h : PairTest 0 m n 0 0 0 0 0 0 v w) :
    Listed (X 0 m n) (Y 0 0 0 0 0 0 v w) := by
  have hv : v ≠ 0 ∨ w ≠ 0 := by
    by_contra! he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨B,h⟩ := h
    obtain ⟨x,hx,_⟩ := h.varies
    apply h.submersion _ hx
    simp [Y,poly_grad]
    rw [show (![0,0,0] : Point) = 0 by apply three_coords <;> rfl, map_zero]
  obtain ⟨r,s,d,hh,hd,rfl,rfl⟩ := direction hv
  let R := (turn r s hh 0).comp flipXY
  have hm : Move (X 0 m n) (Y 0 0 0 0 0 0 (d*r) (d*s))
      (P.first false) (poly 0 0 0 0 1 0 (m*r+n*s) 0 (n*r-m*s)) := by
    refine .mk R 0 (1/(2*d)) 0 1 0 0 (by simp [hd.ne']) (fun p => ?_) (fun p => ?_)
    · unfold R
      rw [Motion.comp_act,turn_act,flipXY_act]
      simp [P.first,P.axis,Y,poly]
      field_simp
      linear_combination -p 0*hh
    unfold R
    rw [Motion.comp_act,turn_act,flipXY_act]
    simp [X,poly]
    ring
  exact hm.back (Slices.listed (hm.test x_smooth poly_smooth h))

end Quadratic.Axis
end Heat.Flows
