module

public import Heat.Helmholtz.Polar

@[expose] public section

/-! The screw symmetry converts the axial second derivative to a second
angular derivative on every disk centred on its axis. -/

noncomputable section
namespace Heat.Helmholtz.Cyl
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {u v w o x : Point} {q r θ h μ : ℝ} {f : Scalar} {B : Set Point}

lemma axial_identity (F : Frame3 u v w) (ha : AnalyticAt ℝ f x)
    (hk : D (q • w + r • az u v θ) (gradient f) x = w ⨯₃ gradient f x) :
    D (r • az u v θ) (gradient f) x ⬝ᵥ (r • az u v θ) -
      r * (gradient f x ⬝ᵥ ray u v θ) = q^2 * (D w (gradient f) x ⬝ᵥ w) := by
  rw [D_vec_add,D_vec_smul] at hk
  have he := congrArg (fun t => t ⬝ᵥ w) hk
  have hz := congrArg (fun t => t ⬝ᵥ (r • az u v θ)) hk
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul] at he hz
  rw [dotProduct_comm (w ⨯₃ _) w,dot_self_cross,D_grad_symm (r • az u v θ) w ha] at he
  rw [skew_dot,map_smul,turn_az F,smul_neg,neg_dotProduct,neg_neg,smul_dotProduct,
    smul_eq_mul,dotProduct_comm (ray _ _ _)] at hz
  linear_combination hz - q * he

lemma axial_bend (F : Frame3 u v w) (ho : IsOpen B) (hf : AnalyticOnNhd ℝ f B)
    (hk : Kills B (Generator.screw o w q).linear (Generator.screw o w q).angular f)
    (hx : rim (o + h • w) u v r θ ∈ B) :
    bend (o + h • w) u v f r θ =
      q^2 * (D w (gradient f) (rim (o + h • w) u v r θ) ⬝ᵥ w) := by
  have he := hk.transport ho hx (hf _ hx)
  change D ((Generator.screw o w q).velocity _) _ _ = w ⨯₃ _ at he
  rw [Generator.screw_velocity,spin_rim F] at he
  exact axial_identity F (hf _ hx) he

theorem screw_disk (F : Frame3 u v w) (ho : IsOpen B) (hf : EigenOn B f μ)
    (hq : q ≠ 0)
    (hk : Kills B (Generator.screw o w q).linear (Generator.screw o w q).angular f)
    (hx : rim (o + h • w) u v r θ ∈ B) :
    r * accel (o + h • w) u v f r θ =
      (μ * r^2) * value (o + h • w) u v f r θ -
      (1 + r^2 / q^2) * bend (o + h • w) u v f r θ := by
  have ha := Reg.eigen_analytic ho hf
  have he := polar_trace F (ha _ hx)
  rw [hf.2 _ hx,axial_bend F ho ha hk hx] at he
  rw [value,axial_bend F ho ha hk hx]
  field_simp
  linear_combination he

lemma continuous_ray (u v : Point) : Continuous (ray u v) :=
  continuous_iff_continuousAt.mpr fun θ => (d_ray u v θ).continuousAt

lemma continuous_az (u v : Point) : Continuous (az u v) :=
  continuous_iff_continuousAt.mpr fun θ => (d_az u v θ).continuousAt

lemma continuous_rim (x u v : Point) :
    Continuous (fun z : ℝ × ℝ => rim x u v z.1 z.2) :=
  continuous_const.add (continuous_fst.smul ((continuous_ray u v).comp continuous_snd))

lemma continuous_dot {E : Type*} [TopologicalSpace E] {a b : E → Point} {z : E}
    (ha : ContinuousAt a z) (hb : ContinuousAt b z) :
    ContinuousAt (fun t => a t ⬝ᵥ b t) z := by
  rw [continuousAt_pi] at ha hb
  simp only [dot₃]
  exact (((ha 0).mul (hb 0)).add ((ha 1).mul (hb 1))).add ((ha 2).mul (hb 2))

lemma continuous_value (ha : AnalyticAt ℝ f (rim x u v r θ)) :
    ContinuousAt (fun z : ℝ × ℝ => value x u v f z.1 z.2) (r,θ) :=
  ha.continuousAt.comp (f := fun z : ℝ × ℝ => rim x u v z.1 z.2)
    (continuous_rim x u v).continuousAt

lemma continuous_speed (ha : AnalyticAt ℝ f (rim x u v r θ)) :
    ContinuousAt (fun z : ℝ × ℝ => speed x u v f z.1 z.2) (r,θ) :=
  continuous_dot ((anaGrad ha).continuousAt.comp (x := (r,θ)) (f := fun z : ℝ × ℝ => rim x u v z.1 z.2)
    (continuous_rim x u v).continuousAt) ((continuous_ray u v).comp continuous_snd).continuousAt

lemma continuous_accel (ha : AnalyticAt ℝ f (rim x u v r θ)) :
    ContinuousAt (fun z : ℝ × ℝ => accel x u v f z.1 z.2) (r,θ) := by
  have hc := (anaGrad ha).fderiv.continuousAt.comp
    (x := (r,θ)) (f := fun z : ℝ × ℝ => rim x u v z.1 z.2) (continuous_rim x u v).continuousAt
  have hl := ((continuous_ray u v).comp continuous_snd).continuousAt (x := (r,θ))
  exact (continuous_speed ha).add (continuous_fst.continuousAt.mul
    (continuous_dot (hc.clm_apply hl) hl))

lemma continuous_bend (ha : AnalyticAt ℝ f (rim x u v r θ)) :
    ContinuousAt (fun z : ℝ × ℝ => bend x u v f z.1 z.2) (r,θ) := by
  have hc := (anaGrad ha).fderiv.continuousAt.comp
    (x := (r,θ)) (f := fun z : ℝ × ℝ => rim x u v z.1 z.2) (continuous_rim x u v).continuousAt
  have hl := (continuous_fst.smul ((continuous_az u v).comp continuous_snd)).continuousAt
    (x := (r,θ))
  exact (continuous_dot (hc.clm_apply hl) hl).sub
    (continuous_fst.continuousAt.mul (continuous_speed ha))

end Heat.Helmholtz.Cyl
