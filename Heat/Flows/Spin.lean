module

public import Heat.Flows.Slices

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Elementary orthogonal changes of coordinates in a transverse plane. -/
namespace Quadratic.Axis

def turn (r s : ℝ) (h : r^2+s^2 = 1) (t : Point) : Motion :=
  ⟨!![1,0,0;0,r,-s;0,s,r],t,by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three] <;>
      linarith only [h]⟩

lemma turn_act (r s : ℝ) (h : r^2+s^2 = 1) (t x : Point) :
    (turn r s h t).act x =
      ![x 0+t 0,r*x 1-s*x 2+t 1,s*x 1+r*x 2+t 2] := by
  apply three_coords <;> simp only [turn,Motion.act,Pi.add_apply,mulVec,dot₃,Matrix.of_apply,
    Matrix.cons_val,zero_mul,one_mul,zero_add,add_zero,neg_mul,sub_eq_add_neg]

lemma direction {m n : ℝ} (hm : m ≠ 0 ∨ n ≠ 0) :
    ∃ r s d : ℝ, r^2+s^2 = 1 ∧ 0 < d ∧ m = d*r ∧ n = d*s := by
  have hh : 0 < m^2+n^2 := by
    rcases hm with hm|hn
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hm) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
  let d := √(m^2+n^2)
  have hd : 0 < d := sqrt_pos.mpr hh
  refine ⟨m/d,n/d,d,?_,hd,(mul_div_cancel₀ _ hd.ne').symm,(mul_div_cancel₀ _ hd.ne').symm⟩
  rw [div_pow,div_pow,← add_div,sq_sqrt hh.le,div_self hh.ne']

def flipXY : Motion := ⟨!![0,1,0;1,0,0;0,0,1],0,by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three]⟩

lemma flipXY_act (p : Point) : flipXY.act p = ![p 1,p 0,p 2] := by
  simp only [flipXY,Motion.act,add_zero]
  apply three_coords <;>
    simp only [mulVec,dot₃,Matrix.of_apply,Matrix.cons_val,zero_mul,one_mul,zero_add,add_zero]

def cycle : Motion := ⟨!![0,0,1;1,0,0;0,1,0],0,by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three]⟩

lemma cycle_act (p : Point) : cycle.act p = ![p 2,p 0,p 1] := by
  simp only [cycle,Motion.act,add_zero]
  apply three_coords <;>
    simp only [mulVec,dot₃,Matrix.of_apply,Matrix.cons_val,zero_mul,one_mul,zero_add,add_zero]

end Quadratic.Axis
end Heat.Flows
