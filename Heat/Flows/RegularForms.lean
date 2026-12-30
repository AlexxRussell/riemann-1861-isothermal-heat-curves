module

public import Heat.Flows.SplitForms

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

def diagonalFrame (r h : ℝ) (hr : 2*r^2 = 1) : Motion :=
  ⟨!![r,r,0;r,-r,0;0,0,1],![0,0,h],by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three] <;>
      linarith only [hr]⟩

lemma diagonalFrame_act (r h : ℝ) (hr : 2*r^2 = 1) (p : Point) :
    (diagonalFrame r h hr).act p = ![r*(p 0+p 1),r*(p 0-p 1),p 2+h] := by
  apply three_coords <;> simp only [diagonalFrame,Motion.act,Pi.add_apply,mulVec,dot₃,
    Matrix.of_apply,Matrix.cons_val,zero_mul,one_mul,zero_add,add_zero] <;> ring

variable {k b c d e f n u v w : ℝ}

set_option maxHeartbeats 1400000 in
lemma regular_split (b n w : ℝ) (hf : f ≠ 0) :
    Listed (X (-1) 0 n) (Y b 0 0 f f 0 0 w) := by
  let r := √(1/2:ℝ)
  have hr : 2*r^2 = 1 := by unfold r; rw [sq_sqrt (by norm_num)]; norm_num
  let h := -(n/2+w/f)
  refine Move.back ?_ (split_listed (1/2+b/f) n)
  refine .mk (diagonalFrame r h hr) (1/2) 0 (-n*h) (1/2) (1/f) (h^2)
    (by simp [hf]) (fun p => ?_) (fun p => ?_)
  · rw [diagonalFrame_act]
    simp only [product,X,Matrix.cons_val,zero_mul,mul_zero,add_zero]
    linear_combination -(p 0*p 1)*hr
  rw [diagonalFrame_act]
  simp only [split,X,Y,poly,Matrix.cons_val,zero_mul,mul_zero,add_zero,zero_add]
  unfold h
  have hh : r^2 = 1/2 := by linarith
  ring_nf
  rw [hh]
  field_simp
  ring

lemma regular_diagonal (w : ℝ) (hk : k ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    Listed (X k 0 0) (Y 0 0 0 e f 0 0 w) := by
  refine Move.finish ?_ (Nine.diagonal (-k) (-e/f) (neg_ne_zero.mpr hk)
    (div_ne_zero (neg_ne_zero.mpr he) hf))
  refine .mk ((Motion.shift ![0,0,-w/f]).comp flipYZ)
    1 0 0 0 (1/f) (w^2/f^2) (by simp [hf]) (fun p => ?_) (fun p => ?_)
  · simp [Motion.comp_act,Motion.shift_act,flipYZ_act,X,D.x]
  rw [Motion.comp_act,Motion.shift_act,flipYZ_act]
  simp [D.y,Y,poly]
  field_simp
  ring

lemma regular_plane (n w : ℝ) (hk : k ≠ 0) (hk' : k ≠ 1) (hf : f ≠ 0) :
    Listed (X k 0 n) (Y 0 0 0 0 f 0 0 w) := by
  have h (p : Point) : cycle.rev.act p = ![p 1,p 2,p 0] := by
    have he : cycle.act ![p 1,p 2,p 0] = p := by rw [cycle_act]; apply three_coords <;> rfl
    exact (congrArg cycle.rev.act he.symm).trans (cycle.rev_act _)
  refine Move.finish ?_ (Nine.plane₁ true 0 (2*n) 0 k hk hk')
  refine .mk ((Motion.shift ![0,0,-w/f]).comp cycle.rev)
    0 (1/f) (w^2/f^2) 1 0 (2*n*w/f) (by simp [hf]) (fun p => ?_) (fun p => ?_)
  · simp [Motion.comp_act,Motion.shift_act,h,P.first,P.squared,Y,poly]
    field_simp
    ring
  simp [Motion.comp_act,Motion.shift_act,h,X,P.second,P.aniso,P.phi]
  field_simp
  ring

theorem PairTest.indefinite (h : PairTest k 0 n b c d e f u v w)
    (hk : k ≠ 0) (hk' : k ≠ 1) (hf : f ≠ 0) :
    Listed (X k 0 n) (Y b c d e f u v w) := by
  obtain ⟨rfl,rfl,rfl,rfl,(⟨rfl,hne⟩|⟨rfl,rfl⟩)⟩ := h.system.regular_pencil hk hk' hf
  · by_cases he : e = 0
    · subst e
      exact regular_plane _ _ hk hk' hf
    have hn := hne.resolve_right he
    subst n
    exact regular_diagonal _ hk he hf
  exact regular_split _ _ _ hf

end Quadratic.Axis
end Heat.Flows
