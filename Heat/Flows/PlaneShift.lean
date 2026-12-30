module

public import Heat.Flows.PlaneForms

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Quadratic


theorem OfDegreeTwo.add {f g : Scalar} {r s : ℝ} (hf : OfDegreeTwo f r) (hg : OfDegreeTwo g s) :
    OfDegreeTwo (fun x => f x + g x) (r+s) := by
  refine ⟨hf.smooth.add hg.smooth,fun p => ?_,fun p q => ?_⟩
  · have he := lap_linear hf.smooth hg.smooth 1 1 p
    simpa only [hf.lap,hg.lap,one_mul] using he
  obtain ⟨c,hc⟩ := hf.segment p q
  obtain ⟨d,hd⟩ := hg.segment p q
  refine ⟨c+d,fun t => ?_⟩
  rw [hc,hd]
  ring

namespace P

def squared (p : Point) : ℝ := p 0^2

lemma dsquared : Partials (squared)
    (fun p => 2*p 0)
    (fun _ => 0)
    (fun _ => 0) := by
  unfold squared
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma squared_data : OfDegreeTwo (squared) (2) := by
  refine ⟨by unfold squared; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dsquared).trace (x := p)
      (r := 2) (s := 0) (t := 0)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    rw [h]
    ring
  · refine ⟨squared (q-p) - squared 0 - ((squared (q-p) - squared (p-q)) / 2),fun t => ?_⟩
    unfold squared
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

def phi (a b c : ℝ) (p : Point) : ℝ := a*p 0^2+b*p 0+c

lemma dphi (a b c : ℝ) : Partials (phi a b c)
    (fun p => 2*a*p 0+b)
    (fun _ => 0)
    (fun _ => 0) := by
  unfold phi
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma phi_data (a b c : ℝ) : OfDegreeTwo (phi a b c) (2*a) := by
  refine ⟨by unfold phi; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dphi a b c).trace (x := p)
      (r := 2*a) (s := 0) (t := 0)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    rw [h]
    ring
  · refine ⟨phi a b c (q-p) - phi a b c 0 - ((phi a b c (q-p) - phi a b c (p-q)) / 2),fun t => ?_⟩
    unfold phi
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring


def first (sq : Bool) : Scalar := if sq then squared else axis

def second (h : Scalar) (a b c : ℝ) (x : Point) := h x + phi a b c x

def slope (sq : Bool) (z : Point) := if sq then 2*z 0 else (1:ℝ)

variable {B : Set Point} {z : Point} {h : Scalar} {a b c m : ℝ} {sq : Bool}

lemma first_data (sq : Bool) : OfDegreeTwo (first sq) (if sq then 2 else 0) := by
  cases sq
  · exact axis_data
  · exact squared_data

lemma second_data (hh : OfDegreeTwo h m) (a b c : ℝ) :
    OfDegreeTwo (second h a b c) (m+2*a) := hh.add (phi_data a b c)

lemma first_grad (sq : Bool) (h : Scalar) (p : Point) :
    gradient (first sq) p = slope sq p • gradient axis p + (0:ℝ) • gradient h p := by
  cases sq
  · simp [first,slope]
  simp only [first,slope,ite_true,dsquared.grad,daxis.grad,zero_smul,add_zero]
  apply three_coords <;> simp [Matrix.cons_val]

lemma second_grad (hh : ContDiff ℝ 2 h) (a b c : ℝ) (p : Point) :
    gradient (second h a b c) p = (2*a*p 0+b) • gradient axis p + (1:ℝ) • gradient h p := by
  have he := grad_linear (hh.differentiable (by decide))
    ((phi_data a b c).smooth.differentiable (by decide)) 1 1 p
  simp only [one_smul,one_mul] at he
  unfold second
  rw [he,(dphi a b c).grad,daxis.grad,one_smul,add_comm]
  congr 1
  apply three_coords <;> simp

lemma reg_iff (hh : ContDiff ℝ 2 h) :
    regular (first sq) (second h a b c) z ↔ slope sq z ≠ 0 ∧ regular axis h z := by
  simpa only [mul_one,zero_mul,sub_zero] using
    regular_transform (first_grad sq h z) (second_grad hh a b c z)

lemma axis_eq (hc : IsPreconnected B) (hd : ∀ x ∈ B, slope sq x ≠ 0)
    {w : Point} (hw : w ∈ B) (hz : z ∈ B)
    (he : first sq w = first sq z) : w 0 = z 0 := by
  cases sq
  · exact he
  change w 0 ^ 2 = z 0 ^ 2 at he
  have hn : 0 ∉ (fun x : Point => x 0) '' B := by
    rintro ⟨x,hx,hx'⟩
    apply hd x hx
    simp [slope,hx']
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (w 0 - z 0)*(w 0+z 0)=0 by linear_combination he)).resolve_right
  intro h
  apply hn
  rcases le_total (w 0) (z 0) with hle|hle
  · exact hc.intermediate_value hw hz (continuous_apply 0).continuousOn
      ⟨by linarith,by linarith⟩
  · exact hc.intermediate_value hz hw (continuous_apply 0).continuousOn
      ⟨by linarith,by linarith⟩


lemma same_fibre (hc : IsPreconnected B) (hz : z ∈ B)
    (hd : ∀ x ∈ B, slope sq x ≠ 0) :
    fibre (first sq) (second h a b c) B z = fibre axis h B z := by
  ext w
  constructor
  · rintro ⟨hw,hf,hs⟩
    have he := axis_eq hc hd hw hz hf
    exact ⟨hw,he,by simpa only [second,phi,he,add_left_inj] using hs⟩
  · rintro ⟨hw,he,hh⟩
    change w 0 = z 0 at he
    refine ⟨hw,?_,?_⟩
    · cases sq <;> simp [first,axis,squared,he]
    · simp only [second,phi,he,hh]

theorem shift (hc : IsPreconnected B) (hz : z ∈ B) (hh : ContDiff ℝ 2 h)
    (hr : ∀ x ∈ B, regular (first sq) (second h a b c) x)
    (hbase : regular axis h z → TwoRanks axis h B z) :
    TwoRanks (first sq) (second h a b c) B z := by
  have hd (x) (hx : x ∈ B) := ((reg_iff hh).mp (hr x hx)).1
  have hdet : slope sq z * 1 - 0 * (2*a*z 0+b) ≠ 0 := by simpa using hd z hz
  have he := change_ranks (a := axis) (b := h) (c := first sq) (d := second h a b c)
    hdet (same_fibre hc hz hd)
    (by
      rintro x ⟨_,he,_⟩
      change x 0 = z 0 at he
      rw [first_grad sq h x]
      simp only [slope,he])
    (by
      rintro x ⟨_,he,_⟩
      change x 0 = z 0 at he
      rw [second_grad hh,he])
  unfold TwoRanks
  rw [he.1,he.2]
  exact hbase ((reg_iff hh).mp (hr z hz)).2

end P
end Quadratic
end Heat.Flows
