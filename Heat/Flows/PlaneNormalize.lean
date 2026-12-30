module

public import Heat.Flows.Slices

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Normalization of the planar slice families P1, P2 and P3. -/
namespace Quadratic.Axis

variable {sq : Bool} {a b c e f u v w : ℝ}

lemma first_fixed (sq : Bool) {x y : Point} (he : x 0 = y 0) :
    P.first sq x = P.first sq y := by
  cases sq <;> simp only [P.first,P.squared,P.axis,he,ite_true,Bool.false_eq_true,ite_false]

lemma normalize_ellipse (sq : Bool) (a u v w : ℝ) (he : e ≠ 0) (hf : f ≠ 0)
    (hn : e ≠ f) : Listed (P.first sq) (poly a 0 0 0 e f u v w) := by
  have hk : f/e ≠ 1 := by rw [ne_eq,div_eq_one_iff_eq he]; exact hn.symm
  refine Move.finish ?_ (Nine.plane₁ sq (a/e) (2*u/e) 0 (f/e) (div_ne_zero hf he) hk)
  refine .mk (Motion.shift ![0,-v/e,-w/f]) 1 0 0 0 (1/e) ((v^2/e+w^2/f)/e)
    (by simp [he]) (fun p => ?_) (fun p => ?_)
  · rw [Motion.shift_act,one_mul,zero_mul,add_zero,add_zero]
    exact first_fixed sq (by simp)
  rw [Motion.shift_act]
  simp only [P.second,P.aniso,P.phi,poly,Pi.add_apply,Matrix.cons_val,mul_zero,
    zero_mul,add_zero,zero_add]
  field_simp
  ring

lemma normalize_parabola (sq : Bool) (a u v : ℝ) (he : e ≠ 0) (hw : w ≠ 0) :
    Listed (P.first sq) (poly a 0 0 0 e 0 u v w) := by
  refine Move.finish ?_ (Nine.plane₂ sq (a/e) (2*u/e) 0 (w/e) (div_ne_zero hw he))
  refine .mk (Motion.shift ![0,-v/e,0]) 1 0 0 0 (1/e) (v^2/e^2) (by simp [he])
    (fun p => ?_) (fun p => ?_)
  · rw [Motion.shift_act,one_mul,zero_mul,add_zero,add_zero]
    exact first_fixed sq (by simp)
  rw [Motion.shift_act]
  simp only [P.second,P.parab,P.phi,poly,Pi.add_apply,Matrix.cons_val,mul_zero,
    zero_mul,add_zero,zero_add]
  field_simp
  ring

def reflection (δ r s : ℝ) (hd : δ^2 = 1) : Motion :=
  ⟨!![1,0,0;0,δ,0;0,0,1],![0,r,s],by
    have hh : δ*δ = 1 := by rw [←pow_two,hd]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three,hh]⟩

lemma reflection_act (δ r s : ℝ) (hd : δ^2 = 1) (p : Point) :
    (reflection δ r s hd).act p = ![p 0,δ*p 1+r,p 2+s] := by
  apply three_coords <;> simp only [reflection,Motion.act,Pi.add_apply,mulVec,dot₃,
    Matrix.of_apply,Matrix.cons_val,zero_mul,one_mul,zero_add,add_zero]

lemma tilt_parameters (he : e ≠ 0) (hf : f ≠ 0) (hb : b ≠ 0) (hk : b^2+e^2 = e*f) :
    ∃ r s δ : ℝ, 0 < r ∧ 0 < s ∧ r^2+s^2 = 1 ∧ s^2 = e/f ∧ r*s = δ*(b/f) ∧ δ^2 = 1 := by
  have he' : 0 < e/f := by
    rw [show e/f = (b^2+e^2)/f^2 by rw [hk]; field_simp]
    exact div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hb)
      (sq_nonneg e)) (sq_pos_of_ne_zero hf)
  have ha : 0 < 1-e/f := by
    have hh : (1-e/f)*(e/f) = (b/f)^2 := by field_simp; linear_combination -hk
    exact pos_of_mul_pos_left (hh.symm ▸ sq_pos_of_ne_zero (div_ne_zero hb hf)) he'.le
  let r := √(1-e/f)
  let s := √(e/f)
  have hr : r^2 = 1-e/f := sq_sqrt ha.le
  have hs : s^2 = e/f := sq_sqrt he'.le
  refine ⟨r,s,r*s/(b/f),sqrt_pos.mpr ha,sqrt_pos.mpr he',by rw [hr,hs]; ring,
    hs,(div_mul_cancel₀ _ (div_ne_zero hb hf)).symm,?_⟩
  rw [div_pow,mul_pow,hr,hs,div_eq_one_iff_eq (pow_ne_zero 2 (div_ne_zero hb hf))]
  field_simp
  linear_combination -hk


set_option maxHeartbeats 1000000 in
lemma normalize_tilt (sq : Bool) (a u v w : ℝ)
    (he : e ≠ 0) (hf : f ≠ 0) (hb : b ≠ 0) (hk : b^2+e^2 = e*f) :
    Listed (P.first sq) (poly a b 0 0 e f u v w) := by
  obtain ⟨r,s,δ,hr,hs,hh,hs',hrs,hd⟩ := tilt_parameters he hf hb hk
  refine Move.finish ?_ (Nine.plane₃ sq (a/f-r^2) ((2*u-2*b*v/e)/f) 0 r s 0 hr hs hh)
  refine .mk (reflection δ (-v/e) (-w/f) hd) 1 0 0 0 (1/f) ((v^2/e+w^2/f)/f)
    (by simp [hf]) (fun p => ?_) (fun p => ?_)
  · rw [reflection_act,one_mul,zero_mul,add_zero,add_zero]
    exact first_fixed sq rfl
  rw [reflection_act]
  simp only [P.second,P.tilted,P.phi,poly,Matrix.cons_val,mul_zero,
    zero_mul,add_zero,zero_add]
  have h₁ : (r*p 0+s*p 1)^2 = r^2*p 0^2+2*(δ*(b/f))*p 0*p 1+(e/f)*p 1^2 := by
    rw [←hrs,←hs']
    ring
  have h₂ : (δ*p 1+-v/e)^2 = p 1^2+2*δ*p 1*(-v/e)+(-v/e)^2 := by
    rw [add_sq,mul_pow,hd]
    ring
  rw [h₁,h₂]
  field_simp
  ring

end Quadratic.Axis
end Heat.Flows
