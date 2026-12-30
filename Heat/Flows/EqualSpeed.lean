module

public import Heat.Flows.EqualBend

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


lemma pitch (d w x : Point) : motion d w x ⬝ᵥ w = d ⬝ᵥ w := by
  rw [motion,add_dotProduct,dotProduct_comm (w ⨯₃ x),dot_self_cross,add_zero]

lemma radius_norm (d w x : Point) : radius d w x ⬝ᵥ radius d w x =
    speed d w x * (w ⬝ᵥ w) - (d ⬝ᵥ w)^2 := by
  rw [radius,cross_dot_cross,dotProduct_comm w (motion d w x),pitch,sq,speed]

lemma bend_eq (d w : Point) : bend d w = fun x =>
    (speed d w x * (w ⬝ᵥ w) - (d ⬝ᵥ w)^2) / (speed d w x * speed d w x) := by
  funext x
  rw [bend,driftVector,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    radius_norm,div_eq_inv_mul,_root_.mul_inv_rev,← mul_assoc]

lemma speed_deriv (d w x z : Point) :
    D z (speed d w) x = 2 * (radius d w x ⬝ᵥ z) := by
  unfold speed radius
  rw [D_dot z (anaMotion d w x) (anaMotion d w x),D_motion,
    dotProduct_comm (w ⨯₃ z),cross_dot,two_mul]

lemma radial_deriv (d w x : Point) (hf : AnalyticAt ℝ f x) :
    radial d w f x = D (driftVector d w x) f x := by
  rw [D_grad _ hf,dotProduct_comm,drift_dot]

lemma along_speed (k : Axis B a b d w) (hx : x ∈ B) :
    D (driftVector d w x) (speed d w) x = 2 * speed d w x * bend d w x := by
  rw [speed_deriv,bend,driftVector,dotProduct_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  have ht := speed_positive k hx
  field_simp

lemma along_bend (k : Axis B a b d w) (hx : x ∈ B) :
    radial d w (bend d w) x =
      2 * bend d w x * ((w ⬝ᵥ w) / speed d w x - 2 * bend d w x) := by
  have ht := speed_positive k hx
  have ha := analytic_speed d w x
  have hu : AnalyticAt ℝ (fun _ : Point => w ⬝ᵥ w) x := analyticAt_const
  have hv : AnalyticAt ℝ (fun _ : Point => (d ⬝ᵥ w)^2) x := analyticAt_const
  rw [radial_deriv _ _ _ (analytic_bend k hx),bend_eq,D_div _ (anaSub (anaMul ha hu) hv)
    (anaMul ha ha) (mul_pos ht ht).ne',D_sub _ (anaMul ha hu) hv,D_mul _ ha hu,D_const,D_const,
    D_mul _ ha ha,along_speed k hx,bend_eq]
  field_simp
  ring


/-- The squared speed of a rotation or screw is intrinsic to the
identified sheets. The zero-bend case includes points on the axis. -/
theorem speed_basic (h : Data B a b) (k : Axis B a b d w) (hw : w ≠ 0) :
    spatial B (fibres a b) (speed d w) := by
  refine ⟨fun z _ => analytic_speed d w z,?_⟩
  intro x hx y hy he
  have h₀ := (bend_on h k).2 _ hx _ hy he
  have h₁ := advected h k (bend_on h k) _ hx _ hy he
  have hp := (dot_pos hw).ne'
  have hx' := speed_positive k hx
  have hy' := speed_positive k hy
  by_cases hz : bend d w x = 0
  · have hz' := h₀.symm.trans hz
    rw [bend_eq] at hz hz'
    have hs := (div_eq_zero_iff.mp hz).resolve_right (mul_pos hx' hx').ne'
    have ht := (div_eq_zero_iff.mp hz').resolve_right (mul_pos hy' hy').ne'
    exact mul_right_cancel₀ hp ((sub_eq_zero.mp hs).trans (sub_eq_zero.mp ht).symm)
  rw [along_bend k hx,along_bend k hy,←h₀] at h₁
  have hs := sub_left_inj.mp (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hz) h₁)
  have ht := (div_eq_div_iff hx'.ne' hy'.ne').mp hs
  exact (mul_left_cancel₀ hp ht).symm

end EqualMetric
end Heat.Flows
