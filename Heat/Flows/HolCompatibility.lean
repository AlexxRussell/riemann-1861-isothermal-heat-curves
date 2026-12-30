module

public import Heat.Flows.HolMixed

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {t : ℝ} {x y : Point} {D : Form} {z : Labels} {U : Set Labels} {F : Profile}

variable {f g : Labels → ℝ} {w : ℂ} {j : ℂ → ℂ} {G : ℝ → ℂ → ℂ}

variable {c u : ℝ} {p : Space} {h : Space → ℝ}


/-- The third component is forced by the complex evolution. Its two
compatibility equations follow from the Cauchy-Riemann equations for
the holomorphic field and commutation of space and time derivatives. -/
theorem closed (ho : IsOpen U) (hi : IsOpen I) (hf : Good U I F)
    (he : RealHeat U I c u F) (ht : t ∈ I) (hz : z ∈ U) :
    closedAt (oneForm c u F) (t,z) := by
  have hd : DifferentiableAt ℝ (oneForm c u F) (t,z) :=
    (smooth_form ho hi hf ht hz).differentiableAt (by simp)
  have hj := field_cr c u ho (hf.spatial _ ht) (fun _ hy => (he _ ht _ hy).1) hz
  have hJ := spatial_deriv (((J_good (c := c) (u := u) ho hi hf).joint _ ht _ hz).differentiableAt (by simp))
  have hs (v) := spatial_deriv (F := fun t => step v (F t)) (((hf.direction ho hi v).joint _ ht _ hz).differentiableAt (by simp))
  have hm := mixed_deriv ho hi hf he ht hz
  have ex (v) : fderiv ℝ (oneForm c u F) (t,z) v xDir =
      -fderiv ℝ (Function.uncurry fun t => step e₂ (F t)) (t,z) v := by
    rw [eval_deriv hd]
    simp only [form_x]
    change fderiv ℝ (-(Function.uncurry fun t => step e₂ (F t))) (t,z) v = _
    simp
  have ey (v) : fderiv ℝ (oneForm c u F) (t,z) v yDir =
      fderiv ℝ (Function.uncurry fun t => step e₁ (F t)) (t,z) v := by
    rw [eval_deriv hd];simp only [form_y];rfl
  have et (v) : fderiv ℝ (oneForm c u F) (t,z) (0,v) τ = step v (J c u (F t)) z := by
    rw [eval_deriv hd]
    simp only [form_τ]
    exact hJ v
  refine ⟨hd,bilinear_ext ?_ ?_ ?_⟩
  · rw [ex,hm,xDir,et,hj.1]
  · rw [ey,hm,yDir,et,hj.2]
  · rw [ey,ex,xDir,yDir,hs e₁ e₁,hs e₂ e₂]
    exact add_eq_zero_iff_eq_neg.mp (he t ht z hz).1

end Hol
end Heat.Flows
