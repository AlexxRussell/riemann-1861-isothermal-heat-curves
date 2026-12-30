module

public import Heat.Flows.QuadraticHeat

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic
namespace D

lemma coefficients (p q : ℝ) :
    ∃ U V W : ℝ, p*(p+1)*U + 2*p*q*V + q*(q+1)*W = 0 ∧
      ((3-p)*U + (1-q)*V ≠ 0 ∨ (1-p)*V + (3-q)*W ≠ 0) := by
  by_cases h : (3-p)*(2*q) + (1-q)*(-(p+1)) ≠ 0 ∨ (1-p)*(-(p+1)) + (3-q)*0 ≠ 0
  · exact ⟨2*q,-(p+1),0,by ring,h⟩
  refine ⟨0,-(q+1),2*p,by ring,?_⟩
  by_contra! h'
  push Not at h
  have hp : p = 1 ∨ p = -1 := by
    have hz : (p-1)*(p+1) = 0 := by linear_combination h.2
    rcases mul_eq_zero.mp hz with hz|hz
    · left; linarith
    · right; linarith
  have hq : q = 1 ∨ q = -1 := by
    have hz : (q-1)*(q+1) = 0 := by linear_combination h'.1
    rcases mul_eq_zero.mp hz with hz|hz
    · left; linarith
    · right; linarith
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> norm_num at h

theorem realized (p q : ℝ) (B : Set Point) (hr : ∀ z ∈ B, regular (x p) (y q) z)
    (hb : Bornology.IsBounded B) : Realized (x p) (y q) B := by
  obtain ⟨U,V,W,hzero,hne⟩ := coefficients p q
  apply realize_quadratic (x_data p) (y_data q) hr hb U V W
    (4*((3-p)*U + (1-q)*V)) (4*((1-p)*V + (3-q)*W)) 0
  · rcases hne with h|h
    · left; exact mul_ne_zero (by norm_num) h
    · right; exact mul_ne_zero (by norm_num) h
  intro z
  rw [quadratic_lap (x_data p) (y_data q),gr]
  simp only [Matrix.cons_val,coeff]
  linear_combination 8*z 2^2*hzero

end D

variable {B : Set Point}

/-- The real part of a shifted complex cubic solves the second-iterate
condition and is transverse to the real label on the entire ball. -/
theorem H.realized (k : ℝ) (hr : ∀ p ∈ B, regular (H.x k) (H.y k) p)
    (hb : Bornology.IsBounded B) : Realized (H.x k) (H.y k) B := by
  have hf := H.x_data k
  have hg := H.y_data k
  have hcont : Continuous (fun p => 6*(-1:ℝ)*H.x k p*H.y k p) :=
    (continuous_const.mul hf.smooth.continuous).mul hg.smooth.continuous
  obtain ⟨M,hM⟩ := shift_nonvanishing hb hcont
  refine chain_witness hf hg hr (cubic_smooth hf.smooth hg.smooth (-1) M)
    (basic_combination (h := fun x y => x^3+3*(-1)*x*y^2+M*y))
    (u := 6) (v := 0) (k := 0) ?_ ?_
  · intro p
    rw [cubic_lap hf hg,H.gr]
    simp only [Matrix.cons_val]
    ring
  intro p hp
  refine ⟨_,_,(cubic_first (hf.smooth.differentiable (by decide))
    (hg.smooth.differentiable (by decide)) (-1) M).grad p,?_⟩
  have hne : cubicRight (-1) M (H.x k) (H.y k) p ≠ 0 := hM _ hp
  rw [mul_zero,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero hne (by norm_num))

namespace P

theorem realized {h : Scalar} {r : ℝ} (hh : OfDegreeTwo h r)
    (hr : ∀ p ∈ B, regular axis h p) : Realized axis h B := by
  have hf := axis_data
  refine chain_witness hf hh hr (cubic_smooth hf.smooth hh.smooth 0 1)
    (basic_combination (h := fun x y => x^3+3*0*x*y^2+1*y))
    (u := 6) (v := 0) (k := r) ?_ ?_
  · intro p
    rw [cubic_lap hf hh]
    have he : gram axis h p 0 = 1 := by
      rw [gram,daxis.grad]
      simp
    rw [he]
    unfold cubicRight
    ring
  intro p _
  refine ⟨_,_,(cubic_first (hf.smooth.differentiable (by decide))
    (hh.smooth.differentiable (by decide)) 0 1).grad p,?_⟩
  norm_num [cubicRight]

theorem shifted_realized {h : Scalar} {r : ℝ} (hh : OfDegreeTwo h r)
    (hc : IsPreconnected B) {sq : Bool} {a b c : ℝ}
    (hr : ∀ p ∈ B, regular (first sq) (second h a b c) p) :
    Realized (first sq) (second h a b c) B := by
  obtain ⟨u,hu,hc₂,hb,hs⟩ := realized hh (fun p hp => ((reg_iff hh.smooth).mp (hr _ hp)).2)
  refine ⟨u,hu,hc₂,?_,hs⟩
  intro t p hp q hq he
  have hq' : q ∈ fibre (first sq) (second h a b c) B p := ⟨hq,pair_eq_iff.mp he.symm⟩
  rw [same_fibre hc hp (fun x hx => ((reg_iff hh.smooth).mp (hr _ hx)).1)] at hq'
  exact hb t p hp q hq (pair_eq_iff.mpr hq'.2).symm

end P

end Quadratic
end Heat.Flows
