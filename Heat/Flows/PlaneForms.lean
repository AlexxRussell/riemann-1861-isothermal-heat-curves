module

public import Heat.Flows.Relabel

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Quadratic

namespace P

def axis (p : Point) : ℝ := p 0

lemma daxis : Partials (axis)
    (fun _ => 1)
    (fun _ => 0)
    (fun _ => 0) := by
  unfold axis
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma axis_data : OfDegreeTwo (axis) (0) := by
  refine ⟨by unfold axis; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (daxis).trace (x := p)
      (r := 0) (s := 0) (t := 0)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    rw [h]
    ring
  · refine ⟨axis (q-p) - axis 0 - ((axis (q-p) - axis (p-q)) / 2),fun t => ?_⟩
    unfold axis
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

def aniso (k : ℝ) (p : Point) : ℝ := p 1^2+k*p 2^2

lemma daniso (k : ℝ) : Partials (aniso k)
    (fun _ => 0)
    (fun p => 2*p 1)
    (fun p => 2*k*p 2) := by
  unfold aniso
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma aniso_data (k : ℝ) : OfDegreeTwo (aniso k) (2*(1+k)) := by
  refine ⟨by unfold aniso; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (daniso k).trace (x := p)
      (r := 0) (s := 2) (t := 2*k)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    rw [h]
    ring
  · refine ⟨aniso k (q-p) - aniso k 0 - ((aniso k (q-p) - aniso k (p-q)) / 2),fun t => ?_⟩
    unfold aniso
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

def parab (d : ℝ) (p : Point) : ℝ := p 1^2+2*d*p 2

lemma dparab (d : ℝ) : Partials (parab d)
    (fun _ => 0)
    (fun p => 2*p 1)
    (fun _ => 2*d) := by
  unfold parab
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma parab_data (d : ℝ) : OfDegreeTwo (parab d) (2) := by
  refine ⟨by unfold parab; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dparab d).trace (x := p)
      (r := 0) (s := 2) (t := 0)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    rw [h]
    ring
  · refine ⟨parab d (q-p) - parab d 0 - ((parab d (q-p) - parab d (p-q)) / 2),fun t => ?_⟩
    unfold parab
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

def tilted (c s d : ℝ) (p : Point) : ℝ := (c*p 0+s*p 1+d)^2+p 2^2

lemma dtilted (c s d : ℝ) : Partials (tilted c s d)
    (fun p => 2*c*(c*p 0+s*p 1+d))
    (fun p => 2*s*(c*p 0+s*p 1+d))
    (fun p => 2*p 2) := by
  unfold tilted
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma tilted_data (c s d : ℝ) (hc : c^2+s^2 = 1) : OfDegreeTwo (tilted c s d) (4) := by
  refine ⟨by unfold tilted; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dtilted c s d).trace (x := p)
      (r := 2*c^2) (s := 2*s^2) (t := 2)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    rw [h]
    linarith
  · refine ⟨tilted c s d (q-p) - tilted c s d 0 - ((tilted c s d (q-p) - tilted c s d (p-q)) / 2),fun t => ?_⟩
    unfold tilted
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring


lemma gram_aniso (k : ℝ) (z : Point) : gram axis (aniso k) z =
    ![1,0,4*(z 1^2+k^2*z 2^2)] := by
  rw [gram_entries daxis (daniso k)]
  apply three_coords <;> simp only [Matrix.cons_val] <;> ring

lemma gram_parab (d : ℝ) (z : Point) : gram axis (parab d) z =
    ![1,0,4*(z 1^2+d^2)] := by
  rw [gram_entries daxis (dparab d)]
  apply three_coords <;> simp only [Matrix.cons_val] <;> ring

lemma gram_tilted {c s : ℝ} (hc : c^2+s^2 = 1) (d : ℝ) (z : Point) :
    gram axis (tilted c s d) z =
    ![1,2*c*(c*z 0+s*z 1+d),4*tilted c s d z] := by
  rw [gram_entries daxis (dtilted c s d)]
  apply three_coords <;> simp only [Matrix.cons_val,tilted]
  · ring
  · ring
  linear_combination 4*(c*z 0+s*z 1+d)^2 * hc

variable {B : Set Point} {z : Point}

theorem ranks_one (ho : IsOpen B) (hz : z ∈ B)
    {k : ℝ} (hk : k ≠ 0) (hk' : k ≠ 1) (hr : regular axis (aniso k) z) :
    TwoRanks axis (aniso k) B z := by
  apply rank_two_by_rigidity ho hz axis_data.smooth.contDiffAt (aniso_data k).smooth.contDiffAt
    hr (d := ![0,0,1])
  · intro h
    norm_num at h
  · intro w _
    refine ⟨4*((w 1^2+k^2*w 2^2)-(z 1^2+k^2*z 2^2)),?_⟩
    apply gram_line <;> simp only [gram_aniso,Matrix.cons_val] <;> ring
  intro t hs hc hm hg w hw
  have hZ (v) (h : v ∈ t) : v 2 ^ 2 = z 2 ^ 2 := by
    have he := (gram_diff (hg _ h)).2.2
    simp only [gram_aniso,Matrix.cons_val] at he
    have ha := (hs h).2.2
    unfold aniso at ha
    apply mul_left_cancel₀ (mul_ne_zero hk (sub_ne_zero.mpr hk'))
    linear_combination he/4 - ha
  have hY (v) (h : v ∈ t) : v 1 ^ 2 = z 1 ^ 2 := by
    simpa only [aniso,hZ _ h,add_left_inj] using (hs h).2.2
  exact three_coords (hs hw).2.1 (square_constant hc (continuous_apply 1) hm hY hw)
    (square_constant hc (continuous_apply 2) hm hZ hw)


theorem ranks_two (ho : IsOpen B) (hz : z ∈ B)
    {d : ℝ} (hd : d ≠ 0) (hr : regular axis (parab d) z) : TwoRanks axis (parab d) B z := by
  apply rank_two_by_rigidity ho hz axis_data.smooth.contDiffAt (parab_data d).smooth.contDiffAt
    hr (d := ![0,0,1])
  · intro h
    norm_num at h
  · intro w _
    refine ⟨4*(w 1^2-z 1^2),?_⟩
    apply gram_line <;> simp only [gram_parab,Matrix.cons_val] <;> ring
  intro t hs hc hm hg w hw
  have hY (v) (h : v ∈ t) : v 1 ^ 2 = z 1 ^ 2 := by
    have he := (gram_diff (hg _ h)).2.2
    simp only [gram_parab,Matrix.cons_val] at he
    linarith
  refine three_coords (hs hw).2.1 (square_constant hc (continuous_apply 1) hm hY hw) ?_
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hd)
  simpa only [parab,hY _ hw,add_right_inj] using (hs hw).2.2

theorem ranks_three (ho : IsOpen B) (hz : z ∈ B)
    {c s d : ℝ} (hc : 0 < c) (hs : 0 < s) (he : c^2+s^2 = 1)
    (hr : regular axis (tilted c s d) z) : TwoRanks axis (tilted c s d) B z := by
  apply rank_two_by_rigidity ho hz axis_data.smooth.contDiffAt
    (tilted_data c s d he).smooth.contDiffAt hr (d := ![0,1,0])
  · intro h
    norm_num at h
  · rintro w ⟨_,hu,hv⟩
    change w 0 = z 0 at hu
    refine ⟨2*c*s*(w 1-z 1),?_⟩
    apply gram_line <;> simp only [gram_tilted he,Matrix.cons_val,hu,hv] <;> ring
  intro t ht hconn hm hg w hw
  have hX (v) (h : v ∈ t) : v 0 = z 0 := (ht h).2.1
  have hY (v) (h : v ∈ t) : v 1 = z 1 := by
    have h' := (gram_diff (hg _ h)).2.1
    simp only [gram_tilted he,Matrix.cons_val,hX _ h] at h'
    apply mul_left_cancel₀ (show 2*c*s ≠ 0 by positivity)
    linear_combination h'
  have hZ (v) (h : v ∈ t) : v 2 ^ 2 = z 2 ^ 2 := by
    simpa only [tilted,hX _ h,hY _ h,add_right_inj] using (ht h).2.2
  exact three_coords (hX _ hw) (hY _ hw) (square_constant hconn (continuous_apply 2) hm hZ hw)

end P
end Quadratic
end Heat.Flows
