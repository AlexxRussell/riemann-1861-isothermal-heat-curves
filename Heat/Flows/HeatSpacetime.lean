module

public import Heat.Flows.HeatJoint

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


open Thermal
open scoped ContDiff
variable {B : Set Point} {I : Set ℝ} {u : ℝ → Scalar} {t : ℝ} {x : Point}


/-- Joint smoothness follows by applying the derivative formula to
the time and coordinate derivatives, each itself a classical heat. -/
theorem ClassicalOn.joint_smooth (h : ClassicalOn B I u) (ho : IsOpen B) (hi : IsOpen I) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ B) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing u with
  | zero =>
    apply contDiffOn_zero.mpr
    exact fun _ hz => (h.field _ hz.1 _ hz.2).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (hi.prod ho)]
    refine ⟨fun _ hz => (h.joint_derivative ho hi hz.1 hz.2).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    apply contDiffOn_clm_apply.mpr
    intro v
    have hd : ContDiffOn ℝ n (fun z : ℝ × Point =>
        laplacian (u z.1) z.2 * v.1 + ∑ i, v.2 i * coordinate i (u z.1) z.2) (I ×ˢ B) := by
      apply ((ih (h.derivative ho hi)).mul contDiffOn_const).add
      apply ContDiffOn.sum
      intro i _
      exact contDiffOn_const.mul (ih (h.coordinate_solution ho hi i))
    apply hd.congr
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    rw [(h.joint_derivative ho hi ht hx).fderiv]
    change laplacian (u t) x * v.1 + fderiv ℝ (u t) x v.2 = _
    apply congrArg (laplacian (u t) x * v.1 + ·)
    calc
      _ = fderiv ℝ (u t) x (∑ i, v.2 i • Pi.single i 1) := congrArg _ (pi_eq_sum_univ' v.2)
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,←(partial_at ((h.heat t ht x hx).1.differentiableAt
          (by decide)) i).deriv]
        rfl

theorem ClassicalOn.smooth_at (h : ClassicalOn B I u) (ho : IsOpen B)
    (hi : IsOpen I) (ht : t ∈ I) (hx : x ∈ B) :
    ContDiffAt ℝ ∞ (Function.uncurry u) (t,x) :=
  (h.joint_smooth ho hi).contDiffAt ((hi.prod ho).mem_nhds ⟨ht,hx⟩)


end Heat.Flows
