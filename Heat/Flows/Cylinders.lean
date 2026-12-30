module

public import Heat.Flows.Quadratic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Quadratic

namespace S

def x (a : ℝ) (p : Point) : ℝ := p 0^2 + 2*a*p 1

lemma dx (a : ℝ) : Partials (x a)
    (fun p => 2*p 0)
    (fun _ => 2*a)
    (fun _ => 0) := by
  unfold x
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma x_data (a : ℝ) : OfDegreeTwo (x a) (2) := by
  refine ⟨by unfold x; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dx a).trace (x := p)
      (r := 2) (s := 0) (t := 0)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    rw [h]
    ring
  · refine ⟨x a (q-p) - x a 0 - ((x a (q-p) - x a (p-q)) / 2),fun t => ?_⟩
    unfold x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

def y (p : Point) : ℝ := p 1^2 + p 2^2

lemma dy : Partials (y)
    (fun _ => 0)
    (fun p => 2*p 1)
    (fun p => 2*p 2) := by
  unfold y
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma y_data : OfDegreeTwo (y) (4) := by
  refine ⟨by unfold y; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dy).trace (x := p)
      (r := 0) (s := 2) (t := 2)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    rw [h]
    ring
  · refine ⟨y (q-p) - y 0 - ((y (q-p) - y (p-q)) / 2),fun t => ?_⟩
    unfold y
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring


lemma gr (a : ℝ) (z : Point) : gram (x a) y z =
    ![4*x a z - 8*a*z 1 + 4*a^2,4*a*z 1,4*y z] := by
  rw [gram_entries (dx a) dy]
  apply three_coords <;> simp only [Matrix.cons_val,x,y] <;> ring

theorem ranks {B : Set Point} (ho : IsOpen B) {z : Point} (hz : z ∈ B)
    {a : ℝ} (ha : a ≠ 0) (hr : regular (x a) y z) : TwoRanks (x a) y B z := by
  apply rank_two_by_rigidity ho hz (x_data a).smooth.contDiffAt y_data.smooth.contDiffAt
    hr (d := ![-2,1,0])
  · intro h
    norm_num at h
  · rintro w ⟨_,hu,hv⟩
    refine ⟨4*a*(w 1 - z 1),?_⟩
    apply gram_line <;> simp only [gr,Matrix.cons_val,hu,hv] <;> ring
  intro s hs hc hm hg w hw
  have hY (v) (h : v ∈ s) : v 1 = z 1 := by
    have he := (gram_diff (hg _ h)).2.1
    simp only [gr,Matrix.cons_val] at he
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) ha) he
  have hX (v) (h : v ∈ s) : v 0 ^ 2 = z 0 ^ 2 := by
    simpa only [x,hY _ h,add_left_inj] using (hs h).2.1
  have hZ (v) (h : v ∈ s) : v 2 ^ 2 = z 2 ^ 2 := by
    simpa only [y,hY _ h,add_right_inj] using (hs h).2.2
  exact three_coords (square_constant hc (continuous_apply 0) hm hX hw) (hY _ hw)
    (square_constant hc (continuous_apply 2) hm hZ hw)

end S

namespace Q

def x (a : ℝ) (p : Point) : ℝ := p 0^2 + 2*a*p 2

lemma dx (a : ℝ) : Partials (x a)
    (fun p => 2*p 0)
    (fun _ => 0)
    (fun _ => 2*a) := by
  unfold x
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma x_data (a : ℝ) : OfDegreeTwo (x a) (2) := by
  refine ⟨by unfold x; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dx a).trace (x := p)
      (r := 2) (s := 0) (t := 0)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    rw [h]
    ring
  · refine ⟨x a (q-p) - x a 0 - ((x a (q-p) - x a (p-q)) / 2),fun t => ?_⟩
    unfold x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

def y (b : ℝ) (p : Point) : ℝ := p 1^2 + 2*b*p 2

lemma dy (b : ℝ) : Partials (y b)
    (fun _ => 0)
    (fun p => 2*p 1)
    (fun _ => 2*b) := by
  unfold y
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma y_data (b : ℝ) : OfDegreeTwo (y b) (2) := by
  refine ⟨by unfold y; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dy b).trace (x := p)
      (r := 0) (s := 2) (t := 0)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    rw [h]
    ring
  · refine ⟨y b (q-p) - y b 0 - ((y b (q-p) - y b (p-q)) / 2),fun t => ?_⟩
    unfold y
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring


lemma gr (a b : ℝ) (z : Point) : gram (x a) (y b) z =
    ![4*x a z - 8*a*z 2 + 4*a^2,4*a*b,4*y b z - 8*b*z 2 + 4*b^2] := by
  rw [gram_entries (dx a) (dy b)]
  apply three_coords <;> simp only [Matrix.cons_val,x,y] <;> ring

theorem ranks {B : Set Point} (ho : IsOpen B) {z : Point} (hz : z ∈ B)
    {a b : ℝ} (ha : a ≠ 0) (hr : regular (x a) (y b) z) : TwoRanks (x a) (y b) B z := by
  apply rank_two_by_rigidity ho hz (x_data a).smooth.contDiffAt (y_data b).smooth.contDiffAt
    hr (d := ![a,0,b])
  · exact fun h => ha (congrFun h 0)
  · rintro w ⟨_,hu,hv⟩
    refine ⟨-8*(w 2 - z 2),?_⟩
    apply gram_line <;> simp only [gr,Matrix.cons_val,hu,hv] <;> ring
  intro s hs hc hm hg w hw
  have hZ (v) (h : v ∈ s) : v 2 = z 2 := by
    have he := (gram_diff (hg _ h)).1
    simp only [gr,Matrix.cons_val,(hs h).2.1,add_left_inj,sub_right_inj] at he
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) ha) he
  have hX (v) (h : v ∈ s) : v 0 ^ 2 = z 0 ^ 2 := by
    simpa only [x,hZ _ h,add_left_inj] using (hs h).2.1
  have hY (v) (h : v ∈ s) : v 1 ^ 2 = z 1 ^ 2 := by
    simpa only [y,hZ _ h,add_left_inj] using (hs h).2.2
  exact three_coords (square_constant hc (continuous_apply 0) hm hX hw)
    (square_constant hc (continuous_apply 1) hm hY hw) (hZ _ hw)

end Q

namespace J

def r (p : Point) : ℝ := p 0^2 + p 2^2

lemma dr : Partials (r)
    (fun p => 2*p 0)
    (fun _ => 0)
    (fun p => 2*p 2) := by
  unfold r
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma r_data : OfDegreeTwo (r) (4) := by
  refine ⟨by unfold r; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dr).trace (x := p)
      (r := 2) (s := 0) (t := 2)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    rw [h]
    ring
  · refine ⟨r (q-p) - r 0 - ((r (q-p) - r (p-q)) / 2),fun t => ?_⟩
    unfold r
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

def h (a : ℝ) (p : Point) : ℝ := p 0*p 1 + a*p 2

lemma dh (a : ℝ) : Partials (h a)
    (fun p => p 1)
    (fun p => p 0)
    (fun _ => a) := by
  unfold h
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma h_data (a : ℝ) : OfDegreeTwo (h a) (0) := by
  refine ⟨by unfold h; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dh a).trace (x := p)
      (r := 0) (s := 0) (t := 0)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    rw [h]
    ring
  · refine ⟨h a (q-p) - h a 0 - ((h a (q-p) - h a (p-q)) / 2),fun t => ?_⟩
    unfold h
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring


lemma gr (a : ℝ) (z : Point) : gram r (h a) z =
    ![4*r z,2*h a z,z 0^2+z 1^2+a^2] := by
  rw [gram_entries dr (dh a)]
  apply three_coords <;> simp only [Matrix.cons_val,r,h] <;> ring

theorem ranks {B : Set Point} (ho : IsOpen B) {z : Point} (hz : z ∈ B)
    {a : ℝ} (hr : regular r (h a) z) : TwoRanks r (h a) B z := by
  apply rank_two_by_rigidity ho hz r_data.smooth.contDiffAt (h_data a).smooth.contDiffAt
    hr (d := ![0,0,1])
  · intro he
    norm_num at he
  · rintro w ⟨_,hu,hv⟩
    refine ⟨w 0^2+w 1^2-(z 0^2+z 1^2),?_⟩
    apply gram_line <;> simp only [gr,Matrix.cons_val,hu,hv] <;> ring
  intro s hs hc hm hg w hw
  have h' (v) (hv : v ∈ s) : v 0^2 + v 1^2 = z 0^2 + z 1^2 := by
    simpa only [gr,Matrix.cons_val,add_left_inj] using (gram_diff (hg _ hv)).2.2
  have hZ (v) (hv : v ∈ s) : v 2 = z 2 := by
    apply product_constant hc (continuous_apply 2) (a := -1) (b := 0) (c := r z) (d := 1)
      (e := 0) (g := z 0^2+z 1^2-r z) (k := 0) (l := -a) (m := h a z)
      (by norm_num) _ hm hv
    intro p hp
    rw [← (hs hp).2.1,← (hs hp).2.2,←h' p hp]
    unfold h r
    ring
  have hX (v) (hv : v ∈ s) : v 0 ^ 2 = z 0 ^ 2 := by
    simpa only [r,hZ _ hv,add_left_inj] using (hs hv).2.1
  have hY (v) (hv : v ∈ s) : v 1 ^ 2 = z 1 ^ 2 := by
    simpa only [hX _ hv,add_right_inj] using h' v hv
  exact three_coords (square_constant hc (continuous_apply 0) hm hX hw)
    (square_constant hc (continuous_apply 1) hm hY hw) (hZ _ hw)

end J

end Quadratic
end Heat.Flows
