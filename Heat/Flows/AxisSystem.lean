module

public import Heat.Flows.Homogenize

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Coordinate identities for a singular first form. The other form
is reduced by a multiple of the first one to clear its (0,0) entry. -/

namespace Quadratic
namespace Axis

def M (k : ℝ) : Mat := !![1,0,0;0,k,0;0,0,0]
def N (b c d e f : ℝ) : Mat := !![0,b,c;b,e,d;c,d,f]

lemma M_symm (k : ℝ) : (M k).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma N_symm (b c d e f : ℝ) : (N b c d e f).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma M_mul (k : ℝ) (p : Point) : M k *ᵥ p = ![p 0,k*p 1,0] := by
  apply three_coords <;> simp only [M,mulVec,dot₃,Matrix.of_apply,Matrix.cons_val,zero_mul,one_mul,zero_add,add_zero]

lemma N_mul (b c d e f : ℝ) (p : Point) :
    N b c d e f *ᵥ p =
      ![b*p 1+c*p 2,b*p 0+e*p 1+d*p 2,c*p 0+d*p 1+f*p 2] := by
  apply three_coords <;> simp only [N,mulVec,dot₃,Matrix.of_apply,Matrix.cons_val,zero_mul,zero_add]

def eqn (k b c d e f a m n u v w x y z t : ℝ) : Point :=
  wedge (M k) (N b c d e f) ![x+t*a,k*y+t*m,t*n]
    ![b*y+c*z+t*u,b*x+e*y+d*z+t*v,c*x+d*y+f*z+t*w]

def System (k b c d e f a m n u v w : ℝ) :=
  ∀ x y z t, eqn k b c d e f a m n u v w x y z t = 0

variable {k b c d e f a m n u v w : ℝ}

lemma system_of_law (h : Law (M k) (N b c d e f) ![a,m,n] ![u,v,w]) :
    System k b c d e f a m n u v w := by
  intro x y z t
  have he := h ![x,y,z] t
  rw [M_mul,N_mul] at he
  unfold eqn
  convert he using 2 <;> apply three_coords <;> simp

lemma System.leading (h : System k b c d e f a m n u v w) (x y z : ℝ) :
    wedge (M k) (N b c d e f) ![x,k*y,0] ![b*y+c*z,b*x+e*y+d*z,c*x+d*y+f*z] = 0 := by
  simpa only [eqn,zero_mul,add_zero] using h x y z 0

macro "expand_wedge" : tactic =>
  `(tactic| simp only [eqn,wedge,first,second,M_mul,N_mul,cross_apply,dot₃,
    Matrix.cons_val,Pi.add_apply,Pi.zero_apply,zero_mul,mul_zero,one_mul,mul_one,
    zero_add,add_zero,sub_zero,zero_sub,neg_zero])

set_option maxHeartbeats 1200000 in
lemma sweep_x (k b c d e f : ℝ) :
    wedge (M k) (N b c d e f) ![1,0,0] ![0,b,c] 2 = b*c^3*k^2*(k-1) := by
  expand_wedge
  ring

set_option maxHeartbeats 1200000 in
lemma sweep_y (k b c d e f : ℝ) :
    wedge (M k) (N b c d e f) ![0,k,0] ![b,e,d] 2 = b*d^3*k^3*(k-1) := by
  expand_wedge
  ring

end Axis
end Quadratic
end Heat.Flows
