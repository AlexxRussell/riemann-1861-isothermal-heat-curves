module

public import Heat.Helmholtz.SumJets

@[expose] public section

/-! Scaling the Laplacian without dividing by the dilating parameter.
The formulas hold at zero as well. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {a b : Scalar} {p x : Point} {t : ℝ}

lemma coordinate_eq (h : a =ᶠ[𝓝 x] b) (i : Fin 3) :
    coordinate i a x = coordinate i b x := by
  have hc : ContinuousAt (fun t => Function.update x i t) (x i) :=
    (hasDerivAt_update x i (x i)).continuousAt
  have he : Tendsto (fun t => Function.update x i t) (𝓝 (x i)) (𝓝 x) := by
    simpa using hc.tendsto
  exact (h.comp_tendsto he).deriv_eq

lemma lap_eq (h : a =ᶠ[𝓝 x] b) : laplacian a x = laplacian b x := by
  have he (i) : coordinate i (coordinate i a) x = coordinate i (coordinate i b) x :=
    coordinate_eq ((eventually_eventually_nhds.mpr h).mono fun _ hh => coordinate_eq hh i) i
  simp only [laplacian,Pi.add_apply,he]

lemma shifted (p : Point) (t : ℝ) (x : Point) :
    HasFDerivAt (fun y : Point => p+t • y) (t • ContinuousLinearMap.id ℝ Point) x :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t).const_add p

lemma affine_first (h : DifferentiableAt ℝ a (p+t • x)) (i : Fin 3) :
    coordinate i (fun y => a (p+t • y)) x = t * coordinate i a (p+t • x) := by
  have he := h.hasFDerivAt.comp x (shifted p t x)
  change coordinate i (a ∘ fun y => p+t • y) x = _
  rw [axis_deriv he.differentiableAt,he.fderiv,axis_deriv h]
  simp [smul_eq_mul]

lemma scalar_first (h : DifferentiableAt ℝ a x) (i : Fin 3) (c : ℝ) :
    coordinate i (fun y => c * a y) x = c * coordinate i a x := by
  have he := h.hasFDerivAt.const_smul c
  change coordinate i (c • a) x = _
  rw [axis_deriv he.differentiableAt,he.fderiv,axis_deriv h]
  rfl

lemma coordinate_diff (h : ContDiffAt ℝ 2 a x) (i : Fin 3) :
    DifferentiableAt ℝ (coordinate i a) x := by
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  apply (hd.clm_apply (differentiableAt_const (axis i))).congr_of_eventuallyEq
  filter_upwards [h.eventually (by decide)] with y hy
  exact axis_deriv (hy.differentiableAt (by norm_num)) i

lemma affine_lap (h : ContDiffAt ℝ 2 a (p+t • x)) :
    laplacian (fun y => a (p+t • y)) x = t^2 * laplacian a (p+t • x) := by
  have he (i) : coordinate i (fun y => a (p+t • y)) =ᶠ[𝓝 x]
      fun y => t * coordinate i a (p+t • y) := by
    filter_upwards [(shifted p t x).continuousAt.eventually (h.eventually (by decide))] with y hy
    exact affine_first (hy.differentiableAt (by norm_num)) i
  have hh (i) : coordinate i (coordinate i (fun y => a (p+t • y))) x =
      t * (t * coordinate i (coordinate i a) (p+t • x)) := by
    have hd := coordinate_diff h i
    have hd' := hd.comp x (shifted p t x).differentiableAt
    change DifferentiableAt ℝ (fun y => coordinate i a (p+t • y)) x at hd'
    rw [coordinate_eq (he i),scalar_first hd',affine_first hd]
  simp only [laplacian,Pi.add_apply,hh]
  ring

lemma scalar_lap (h : ContDiffAt ℝ 2 a x) (c : ℝ) :
    laplacian (fun y => c * a y) x = c * laplacian a x := by
  have he (i) : coordinate i (fun y => c * a y) =ᶠ[𝓝 x]
      fun y => c * coordinate i a y :=
    (h.eventually (by decide)).mono fun _ hy => scalar_first (hy.differentiableAt (by norm_num)) i _
  have hh (i) : coordinate i (coordinate i (fun y => c * a y)) x =
      c * coordinate i (coordinate i a) x := by
    rw [coordinate_eq (he i),scalar_first (coordinate_diff h i)]
  simp only [laplacian,Pi.add_apply,hh]
  ring

theorem lap_scale (P : Jets) (n : ℕ) (t : ℝ) (x : Point) :
    t^2 * laplacian (piece P n) (t • x) = t^n * laplacian (piece P n) x := by
  have ha (y) := ((band_piece P n).analytic y).contDiffAt (n := 2)
  have he := affine_lap (p := 0) (t := t) (x := x) (ha _)
  simp only [zero_add,piece_scale] at he
  exact he.symm.trans (scalar_lap (ha x) _)

end Heat.Helmholtz.Taylor
