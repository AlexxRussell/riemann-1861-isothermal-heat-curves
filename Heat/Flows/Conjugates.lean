module

public import Heat.Flows.Quadratic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Quadratic

namespace H

def x (k : ℝ) (p : Point) : ℝ := p 2 + k*(p 0^2-p 1^2)

lemma dx (k : ℝ) : Partials (x k)
    (fun p => 2*k*p 0)
    (fun p => -2*k*p 1)
    (fun _ => 1) := by
  unfold x
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma x_data (k : ℝ) : OfDegreeTwo (x k) (0) := by
  refine ⟨by unfold x; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dx k).trace (x := p)
      (r := 2*k) (s := -2*k) (t := 0)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    rw [h]
    ring
  · refine ⟨x k (q-p) - x k 0 - ((x k (q-p) - x k (p-q)) / 2),fun t => ?_⟩
    unfold x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

def y (k : ℝ) (p : Point) : ℝ := 2*k*p 0*p 1

lemma dy (k : ℝ) : Partials (y k)
    (fun p => 2*k*p 1)
    (fun p => 2*k*p 0)
    (fun _ => 0) := by
  unfold y
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma y_data (k : ℝ) : OfDegreeTwo (y k) (0) := by
  refine ⟨by unfold y; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dy k).trace (x := p)
      (r := 0) (s := 0) (t := 0)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    rw [h]
    ring
  · refine ⟨y k (q-p) - y k 0 - ((y k (q-p) - y k (p-q)) / 2),fun t => ?_⟩
    unfold y
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring


lemma gr (k : ℝ) (z : Point) : gram (x k) (y k) z =
    ![1 + 4*k^2*(z 0^2+z 1^2),0,4*k^2*(z 0^2+z 1^2)] := by
  rw [gram_entries (dx k) (dy k)]
  apply three_coords <;> simp only [Matrix.cons_val] <;> ring

theorem ranks {B : Set Point} (ho : IsOpen B) {z : Point} (hz : z ∈ B)
    {k : ℝ} (hk : 0 < k) (hr : regular (x k) (y k) z) : TwoRanks (x k) (y k) B z := by
  apply rank_two_by_rigidity ho hz (x_data k).smooth.contDiffAt (y_data k).smooth.contDiffAt
    hr (d := ![1,0,1])
  · intro h
    norm_num at h
  · rintro w _
    refine ⟨4*k^2*(w 0^2+w 1^2 - (z 0^2+z 1^2)),?_⟩
    apply gram_line <;> simp only [gr,Matrix.cons_val] <;> ring
  intro s hs hc hm hg w hw
  have hR (v) (h : v ∈ s) : v 0^2 + v 1^2 = z 0^2 + z 1^2 := by
    have he := (gram_diff (hg _ h)).2.2
    simp only [gr,Matrix.cons_val] at he
    exact mul_left_cancel₀ (show 4*k^2 ≠ 0 by positivity) he
  have hP (v) (h : v ∈ s) : v 0 * v 1 = z 0 * z 1 := by
    apply mul_left_cancel₀ (show 2*k ≠ 0 by positivity)
    simpa only [y,mul_assoc] using (hs h).2.2
  have hA : w 0 + w 1 = z 0 + z 1 := by
    apply square_constant hc ((continuous_apply 0).add (continuous_apply 1)) hm _ hw
    intro v hv
    simp only [Pi.add_apply]
    linear_combination hR v hv + 2 * hP v hv
  have hB : w 0 - w 1 = z 0 - z 1 := by
    apply square_constant hc ((continuous_apply 0).sub (continuous_apply 1)) hm _ hw
    intro v hv
    simp only [Pi.sub_apply]
    linear_combination hR v hv - 2 * hP v hv
  have hX : w 0 = z 0 := by linarith
  have hY : w 1 = z 1 := by linarith
  exact three_coords hX hY (by simpa only [x,hX,hY,add_left_inj] using (hs hw).2.1)

end H

namespace RealC

def x (u v d : ℝ) (p : Point) : ℝ := (u*p 0 + v*p 1)^2 + (p 2-d)^2

lemma dx (u v d : ℝ) : Partials (x u v d)
    (fun p => 2*u*(u*p 0+v*p 1))
    (fun p => 2*v*(u*p 0+v*p 1))
    (fun p => 2*(p 2-d)) := by
  unfold x
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma x_data (u v d : ℝ) (hu : u^2+v^2 = 1) : OfDegreeTwo (x u v d) (4) := by
  refine ⟨by unfold x; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dx u v d).trace (x := p)
      (r := 2*u^2) (s := 2*v^2) (t := 2)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    rw [h]
    linarith
  · refine ⟨x u v d (q-p) - x u v d 0 - ((x u v d (q-p) - x u v d (p-q)) / 2),fun t => ?_⟩
    unfold x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring


def form (u v : ℝ) (p : Point) : ℝ := u*p 0 + v*p 1

def mixed (u v a b d e : ℝ) (p : Point) :=
  (u*a+v*b)*form u v p * form a b p + (p 2-d)*(p 2-e)

variable {u v a b : ℝ}

lemma gr (hu : u^2+v^2 = 1) (ha : a^2+b^2 = 1) (d e : ℝ) (z : Point) :
    gram (x u v d) (x a b e) z =
    ![4*x u v d z,4*mixed u v a b d e z,4*x a b e z] := by
  rw [gram_entries (dx u v d) (dx a b e)]
  apply three_coords <;> simp only [Matrix.cons_val,x,mixed,form]
  · linear_combination 4*(u*z 0+v*z 1)^2 * hu
  · ring
  · linear_combination 4*(a*z 0+b*z 1)^2 * ha

theorem ranks {B : Set Point} (ho : IsOpen B) {z : Point} (hz : z ∈ B)
    (hu : u^2+v^2 = 1) (ha : a^2+b^2 = 1) (hne : u*b-v*a ≠ 0)
    {d e : ℝ} (hr : regular (x u v d) (x a b e) z) :
    TwoRanks (x u v d) (x a b e) B z := by
  apply rank_two_by_rigidity ho hz (x_data u v d hu).smooth.contDiffAt
    (x_data a b e ha).smooth.contDiffAt hr (d := ![0,1,0])
  · intro h
    norm_num at h
  · rintro w ⟨_,hx,hy⟩
    refine ⟨4*(mixed u v a b d e w - mixed u v a b d e z),?_⟩
    apply gram_line <;> simp only [gr hu ha,Matrix.cons_val,hx,hy] <;> ring
  intro s hs hc hm hg w hw
  have hM (p) (hp : p ∈ s) : mixed u v a b d e p = mixed u v a b d e z := by
    have he := (gram_diff (hg _ hp)).2.1
    simp only [gr hu ha,Matrix.cons_val] at he
    linarith
  let ρ := (u*a+v*b)^2
  have hρ : -ρ * (-1) ≠ (-1:ℝ)^2 := by
    have h : ρ + (u*b-v*a)^2 = 1 := by
      unfold ρ
      linear_combination (a^2+b^2)*hu + ha
    linarith [sq_pos_of_ne_zero hne]
  have hZ (q) (hq : q ∈ s) : q 2 = z 2 := by
    apply product_constant hc (continuous_apply 2) (a := -ρ) (b := 2*ρ*d)
      (c := ρ*(x u v d z - d^2)) (d := -1) (e := 2*e) (g := x a b e z - e^2)
      (k := -1) (l := d+e) (m := mixed u v a b d e z - d*e) hρ _ hm hq
    intro p hp
    rw [← (hs hp).2.1,← (hs hp).2.2,←hM p hp]
    unfold ρ x mixed form
    ring
  have hU : form u v w = form u v z := by
    apply square_constant hc (by unfold form; fun_prop : Continuous (form u v)) hm _ hw
    intro p hp
    simpa only [form,x,hZ _ hp,add_left_inj] using (hs hp).2.1
  have hV : form a b w = form a b z := by
    apply square_constant hc (by unfold form; fun_prop : Continuous (form a b)) hm _ hw
    intro p hp
    simpa only [form,x,hZ _ hp,add_left_inj] using (hs hp).2.2
  unfold form at hU hV
  refine three_coords ?_ ?_ (hZ _ hw)
  · apply mul_left_cancel₀ hne
    linear_combination b*hU-v*hV
  · apply mul_left_cancel₀ hne
    linear_combination u*hV-a*hU

end RealC

namespace ComplexC

def x (u v d e : ℝ) (p : Point) : ℝ := u^2*p 0^2 - v^2*p 1^2 + (p 2-d)^2 - e^2

lemma dx (u v d e : ℝ) : Partials (x u v d e)
    (fun p => 2*u^2*p 0)
    (fun p => -2*v^2*p 1)
    (fun p => 2*(p 2-d)) := by
  unfold x
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma x_data (u v d e : ℝ) (hu : u^2-v^2 = 1) : OfDegreeTwo (x u v d e) (4) := by
  refine ⟨by unfold x; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dx u v d e).trace (x := p)
      (r := 2*u^2) (s := -2*v^2) (t := 2)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    rw [h]
    linarith
  · refine ⟨x u v d e (q-p) - x u v d e 0 - ((x u v d e (q-p) - x u v d e (p-q)) / 2),fun t => ?_⟩
    unfold x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

def y (u v d e : ℝ) (p : Point) : ℝ := 2*u*v*p 0*p 1 - 2*e*(p 2-d)

lemma dy (u v d e : ℝ) : Partials (y u v d e)
    (fun p => 2*u*v*p 1)
    (fun p => 2*u*v*p 0)
    (fun _ => -2*e) := by
  unfold y
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma y_data (u v d e : ℝ) : OfDegreeTwo (y u v d e) (0) := by
  refine ⟨by unfold y; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dy u v d e).trace (x := p)
      (r := 0) (s := 0) (t := 0)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    rw [h]
    ring
  · refine ⟨y u v d e (q-p) - y u v d e 0 - ((y u v d e (q-p) - y u v d e (p-q)) / 2),fun t => ?_⟩
    unfold y
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring


def rad (z : Point) := z 0 ^ 2 + z 1 ^ 2

def normY (u v e : ℝ) (z : Point) := 4*u^2*v^2*rad z + 4*e^2

variable {u v d e : ℝ}

lemma gr (hu : u^2-v^2 = 1) (d e : ℝ) (z : Point) :
    gram (x u v d e) (y u v d e) z =
    ![4*x u v d e z + normY u v e z,2*y u v d e z,normY u v e z] := by
  rw [gram_entries (dx u v d e) (dy u v d e)]
  apply three_coords <;> simp only [Matrix.cons_val,x,y,normY,rad]
  · linear_combination 4*(u^2*z 0^2-v^2*z 1^2)*hu
  · linear_combination 4*u*v*z 0*z 1*hu
  · ring

lemma fixed_height {s : Set Point} {z : Point} (hc : IsPreconnected s)
    (hm : z ∈ s) (hu : u*v ≠ 0)
    (hs : ∀ p ∈ s, x u v d e p = x u v d e z ∧ y u v d e p = y u v d e z)
    (hR : ∀ p ∈ s, rad p = rad z) (w) (hw : w ∈ s) : w 2 = z 2 := by
  let K := u^2+v^2
  let T := (2*u*v)^2
  have hT : -T * 1 ≠ (0:ℝ)^2 := by
    have hh : 2*u*v ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero (by norm_num) hu
    simp [T,hh]
  suffices w 2 - d = z 2 - d by linarith
  apply product_constant hc (f := fun p => p 2-d) (by fun_prop)
    (a := -T) (b := 0) (c := T*(x u v d e z + v^2*rad z + e^2))
    (d := 1) (e := 0) (g := u^2*rad z - x u v d e z - e^2)
    (k := 0) (l := 2*K*e) (m := K*y u v d e z) hT _ hm hw
  intro p hp
  rw [← (hs p hp).1,← (hs p hp).2,←hR p hp]
  unfold K T x y rad
  ring

theorem ranks {B : Set Point} (ho : IsOpen B) {z : Point} (hz : z ∈ B)
    (hu : u^2-v^2 = 1) (hne : u*v ≠ 0) (hr : regular (x u v d e) (y u v d e) z) :
    TwoRanks (x u v d e) (y u v d e) B z := by
  apply rank_two_by_rigidity ho hz (x_data u v d e hu).smooth.contDiffAt
    (y_data u v d e).smooth.contDiffAt hr (d := ![1,0,1])
  · intro h
    norm_num at h
  · rintro w ⟨_,hx,hy⟩
    refine ⟨normY u v e w - normY u v e z,?_⟩
    apply gram_line <;> simp only [gr hu,Matrix.cons_val,hx,hy] <;> ring
  intro s hs hc hm hg w hw
  have hR (p) (hp : p ∈ s) : rad p = rad z := by
    have he := (gram_diff (hg _ hp)).2.2
    simp only [gr hu,Matrix.cons_val,normY,add_left_inj] at he
    exact mul_left_cancel₀ (by
      rw [mul_assoc,← mul_pow]
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ hne)) he
  have hZ := fixed_height (d := d) (e := e) hc hm hne (fun _ h => (hs h).2) hR
  have hK : u^2+v^2 ≠ 0 := by nlinarith [sq_nonneg v]
  have hX (p) (hp : p ∈ s) : p 0 ^ 2 = z 0 ^ 2 := by
    have he := (hs hp).2.1
    have h := hR p hp
    unfold x at he
    unfold rad at h
    rw [hZ _ hp] at he
    apply mul_left_cancel₀ hK
    linear_combination he + v^2*h
  have hY (p) (hp : p ∈ s) : p 1 ^ 2 = z 1 ^ 2 := by
    simpa only [rad,hX _ hp,add_right_inj] using hR p hp
  exact three_coords (square_constant hc (continuous_apply 0) hm hX hw)
    (square_constant hc (continuous_apply 1) hm hY hw) (hZ _ hw)

end ComplexC

end Quadratic
end Heat.Flows
