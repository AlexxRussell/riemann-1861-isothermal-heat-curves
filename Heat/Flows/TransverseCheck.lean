module

public import Heat.Flows.TransverseReduce

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

variable {b c e f m n u v w : ℝ}

set_option maxHeartbeats 3600000 in
lemma transverse_test (h : Transverse 0 0 e f m n 0 v w) (y z : ℝ) :
    (e-f)*(e*m*(f*z+w)^3 + f*(e*y+v)^3*n) = 0 := by
  have hz := congrFun (h 1 y z 1) 1
  simp only [eqn,wedge,first,second,M_mul,N_mul,cross_apply,dot₃,
    Matrix.cons_val,Pi.add_apply,Pi.zero_apply,zero_mul,mul_zero,one_mul,mul_one,
    zero_add,add_zero,sub_zero,zero_sub] at hz
  linear_combination -hz

lemma transverse_nonzero (h : Transverse 0 0 e f m n 0 v w)
    (he : e ≠ 0) (hf : f ≠ 0) (hm : m ≠ 0 ∨ n ≠ 0) : e = f := by
  by_contra hne
  have ha (x y : ℝ) : e*m*y^3 + f*x^3*n = 0 := by
    have h' := (mul_eq_zero.mp (transverse_test h ((x-v)/e) ((y-w)/f))).resolve_left
      (sub_ne_zero.mpr hne)
    rwa [mul_div_cancel₀ _ hf,mul_div_cancel₀ _ he,sub_add_cancel,sub_add_cancel] at h'
  rcases hm with hm|hn
  · simpa [he,hm] using ha 0 1
  · simpa [hf,hn] using ha 1 0

theorem transverse_one (h : Transverse 0 0 e 0 m n 0 v w) (he : e ≠ 0) :
    m = 0 ∨ w = 0 := by
  simpa [he,mul_eq_zero] using transverse_test h 0 0

theorem transverse_zero (h : Transverse 0 0 0 f m n 0 v w) (hf : f ≠ 0) :
    n = 0 ∨ v = 0 := by
  simpa [hf,mul_eq_zero,or_comm] using transverse_test h 0 0

end Quadratic.Axis
end Heat.Flows
