module

public import Heat.Flows.RegularForms
public import Heat.Flows.CommonAxis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

/-! An elementary plane rotation suffices when a coordinate axis
has already been chosen. -/

lemma root_of_endpoints {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hc : Continuous f) (he : f a = -f 0) : ∃ t, f t = 0 := by
  suffices (0:ℝ) ∈ f '' Icc 0 a by
    obtain ⟨t,_,ht⟩ := this
    exact ⟨t,ht⟩
  rcases le_total (f 0) 0 with h|h
  · exact intermediate_value_Icc ha hc.continuousOn ⟨h,by linarith⟩
  exact intermediate_value_Icc' ha hc.continuousOn ⟨by linarith,h⟩

lemma plane_angle (e d f : ℝ) :
    ∃ r s : ℝ, r^2+s^2 = 1 ∧ d*(r^2-s^2)+(f-e)*r*s = 0 := by
  let g (t : ℝ) := d*(cos t^2-sin t^2)+(f-e)*cos t*sin t
  have hc : Continuous g := by unfold g; fun_prop
  obtain ⟨t,ht⟩ := root_of_endpoints pi_div_two_pos.le hc (by simp [g])
  exact ⟨cos t,sin t,cos_sq_add_sin_sq _,ht⟩

def spin (r s : ℝ) (h : r^2+s^2 = 1) : Motion :=
  ⟨!![r,-s,0;s,r,0;0,0,1],0,by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three] <;>
      linarith only [h]⟩

lemma spin_act (r s : ℝ) (h : r^2+s^2 = 1) (x : Point) :
    (spin r s h).act x = ![r*x 0-s*x 1,s*x 0+r*x 1,x 2] := by
  apply three_coords <;> simp only [spin,Motion.act,add_zero,mulVec,dot₃,Matrix.of_apply,
    Matrix.cons_val,zero_mul,one_mul,zero_add,neg_mul,sub_eq_add_neg]

lemma transverse (a b c d e f u v w : ℝ) :
    ∃ (r s : ℝ) (h : r^2+s^2 = 1) (B C E F V W : ℝ),
      ∀ p, poly a B C 0 E F u V W p = poly a b c d e f u v w ((turn r s h 0).act p) := by
  obtain ⟨r,s,h,he⟩ := plane_angle e d f
  refine ⟨r,s,h,b*r+c*s,c*r-b*s,e*r^2+2*d*r*s+f*s^2,e*s^2-2*d*r*s+f*r^2,
    v*r+w*s,w*r-v*s,fun p => ?_⟩
  rw [turn_act]
  simp only [poly,Pi.zero_apply,add_zero,Matrix.cons_val]
  linear_combination -2*p 1*p 2*he

end Quadratic.Axis
end Heat.Flows
