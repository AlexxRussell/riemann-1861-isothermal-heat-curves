module

public import Heat.Helmholtz.CylinderLaws

@[expose] public section

/-! The flat Bochner identity in the three Cartesian directions. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


variable {r : Scalar} {x : Point}

def normHessian (r : Scalar) (x : Point) :=
  ∑ i, speedSq (D (axis i) r) x

lemma lap_at (hr : AnalyticAt ℝ r x) :
    Line.lap (Null.atPoint hr) = Null.atPoint (Fiber.anaLap hr) := by
  let A (i : Fin 3) := anaD (anaD hr (axis i)) (axis i)
  apply (Null.eq_iff (((A 0).add (A 1)).add (A 2)) (Fiber.anaLap hr)).mpr
  filter_upwards [hr.eventually_analyticAt] with y hy
  simpa only [Pi.add_apply,Null.D_axis₂ hy] using (lap_trace hy).symm

lemma lap_direction (hr : AnalyticAt ℝ r x) (u : Point) :
    laplacian (D u r) x = D u (laplacian r) x := by
  have h := Line.lap_diff (Null.atPoint hr) u
  rw [lap_at hr,Null.value,Null.value,lap_at] at h
  exact congrArg (Line.evaluate x) h

lemma bochner (hr : AnalyticAt ℝ r x) :
    laplacian (speedSq r) x =
      2 * normHessian r x + 2 * (gradient r x ⬝ᵥ gradient (laplacian r) x) := by
  let A (i : Fin 3) := D (axis i) r
  let f (i : Fin 3) := fun z => A i z ^ 2
  have ha (i : Fin 3) : AnalyticAt ℝ (A i) x := anaD hr _
  have hf (i : Fin 3) : AnalyticAt ℝ (f i) x := (ha i).pow _
  have he : speedSq r =ᶠ[𝓝 x] fun z => f 0 z + f 1 z + f 2 z := by
    filter_upwards [hr.eventually_analyticAt] with z hz
    simp only [speedSq,f,A,Null.D_axis hz,dot₃,pow_two]
  have hl (i : Fin 3) : laplacian (f i) x =
      2 * gradient r x i * gradient (laplacian r) x i + 2 * speedSq (A i) x := by
    rw [show f i = (fun z => D (axis i) r z ^ 2) from rfl,
      Weighted.lap_square (anaD hr _).contDiffAt,lap_direction hr,Null.D_axis hr,
      Null.D_axis (Fiber.anaLap hr)]
    rfl
  have hs : AnalyticAt ℝ (fun z => f 0 z + f 1 z) x := (hf 0).add (hf 1)
  rw [lap_congr he,Weighted.lap_add hs.contDiffAt (hf 2).contDiffAt,
    Weighted.lap_add (hf 0).contDiffAt (hf 1).contDiffAt,hl,hl,hl,normHessian,Fin.sum_univ_three,dot₃]
  unfold A
  ring

end Heat.Helmholtz.Cylinder
