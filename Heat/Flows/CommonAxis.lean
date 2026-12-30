module

public import Heat.Flows.KernelReduce

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Common kernel. The coordinate along it is free in the first
equation and has a nonzero linear coefficient in the second. -/
namespace Quadratic.Axis

variable {b e k u v w : ℝ}

abbrev Flat (k b e u v w : ℝ) := System k b 0 0 e 0 0 0 0 u v w

set_option maxHeartbeats 3500000 in
lemma flat_x (h : Flat k b e u v w) (hw : w ≠ 0) (t : ℝ) (ht : t ≠ 0) :
    k*(k-1)*(b*(k+1)+k*t*v) = 0 := by
  have he : eqn k b 0 0 e 0 0 0 0 u v w 1 0 0 t 2 =
      (t*w)^3 * (k*(k-1)*(b*(k+1)+k*t*v)) := by
    expand_wedge
    ring
  rw [h] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 3 (mul_ne_zero ht hw))

set_option maxHeartbeats 3500000 in
lemma flat_y (h : Flat k b e u v w) (hw : w ≠ 0) (t : ℝ) (ht : t ≠ 0) :
    k^3*(k-1)*(b*(k+1)+t*u) = 0 := by
  have he : eqn k b 0 0 e 0 0 0 0 u v w 0 1 0 t 2 =
      (t*w)^3 * (k^3*(k-1)*(b*(k+1)+t*u)) := by
    expand_wedge
    ring
  rw [h] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 3 (mul_ne_zero ht hw))

set_option maxHeartbeats 3000000 in
lemma flat_mixed (h : Flat k b e 0 0 w) (hw : w ≠ 0) (hk : k ≠ 0) (hk' : k ≠ 1) :
    b*e = 0 := by
  have he : eqn k b 0 0 e 0 0 0 0 0 0 w 1 0 0 1 1 =
      (-k*w^3*(k-1)) * (b*e) := by
    expand_wedge
    ring
  rw [h] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk) (pow_ne_zero 3 hw)) (sub_ne_zero.mpr hk'))

theorem common_reduction (h : Flat k b e u v w) (hw : w ≠ 0) (hk : k ≠ 0) (hk' : k ≠ 1) :
    u = 0 ∧ v = 0 ∧ (b = 0 ∨ (k = -1 ∧ e = 0)) := by
  have h₀ := mul_ne_zero hk (sub_ne_zero.mpr hk')
  have h₁ := mul_ne_zero (pow_ne_zero 3 hk) (sub_ne_zero.mpr hk')
  have ha (t : ℝ) (ht : t ≠ 0) := (mul_eq_zero.mp (flat_x h hw t ht)).resolve_left h₀
  have hb (t : ℝ) (ht : t ≠ 0) := (mul_eq_zero.mp (flat_y h hw t ht)).resolve_left h₁
  have hu : u = 0 := by linarith [hb 1 one_ne_zero,hb 2 (by norm_num)]
  have hv : v = 0 := (mul_eq_zero.mp (show k*v = 0 by
    linarith [ha 1 one_ne_zero,ha 2 (by norm_num)])).resolve_left hk
  subst u v
  refine ⟨rfl,rfl,?_⟩
  by_cases hb' : b = 0
  · exact Or.inl hb'
  have hp : b*(k+1) = 0 := by linarith [hb 1 one_ne_zero]
  exact Or.inr ⟨by linarith [(mul_eq_zero.mp hp).resolve_left hb'],
    (mul_eq_zero.mp (flat_mixed h hw hk hk')).resolve_left hb'⟩


set_option maxHeartbeats 4500000 in
lemma circle_flat (h : Flat 1 0 e u v w) (hw : w ≠ 0) (he : e ≠ 0) :
    u = 0 ∧ v = 0 := by
  have h₁ : eqn 1 0 0 0 e 0 0 0 0 u v w 1 0 0 1 0 -
      eqn 1 0 0 0 e 0 0 0 0 u v w (-1) 0 0 1 0 = 2*w^3*e^2*v := by
    expand_wedge
    ring
  have h₂ : eqn 1 0 0 0 e 0 0 0 0 u v w 0 (-1) 0 1 0 -
      eqn 1 0 0 0 e 0 0 0 0 u v w 0 1 0 1 0 = 2*w^3*e^2*u := by
    expand_wedge
    ring
  rw [h,h,sub_self] at h₁ h₂
  have hn : 2*w^3*e^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hw)) (pow_ne_zero 2 he)
  exact ⟨(mul_eq_zero.mp h₂.symm).resolve_left hn,(mul_eq_zero.mp h₁.symm).resolve_left hn⟩

end Quadratic.Axis
end Heat.Flows
