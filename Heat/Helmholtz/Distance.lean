module

public import Heat.Helmholtz.Support

@[expose] public section

/-! Plane, cylinder and sphere coordinates.  In the planar case an additive
constant chooses the origin of signed distance. On a finite ball we can
and will choose it to make the coordinate positive. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Support

variable {A : Support} {x o d : Point} {a : Scalar}

/-- The planar coordinate is signed distance, with an adjustable origin. -/
def dist : Support → ℝ → Scalar
  | .plane d, z => fun x => d ⬝ᵥ x + z
  | .radial o d, _ => fun x => √(proj d (x-o) ⬝ᵥ proj d (x-o))

def j : Support → ℝ
  | .plane _ => 0
  | .radial _ d => 2 - d ⬝ᵥ d

lemma index (hv : A.Valid) : A.j = 0 ∨ A.j = 1 ∨ A.j = 2 := by
  cases A with
  | plane _ => exact Or.inl rfl
  | radial o d =>
    rcases (show AxisDir d from hv) with rfl|hd
    · exact Or.inr (Or.inr (by simp [j]))
    exact Or.inr (Or.inl (by norm_num [j,hd]))

lemma anaDist (hn : A.field x ≠ 0) (z : ℝ) : AnalyticAt ℝ (A.dist z) x := by
  cases A with
  | plane d => exact anaAdd (anaDot analyticAt_const analyticAt_id) analyticAt_const
  | radial o d =>
    have hw := (Support.radial o d).analytic x
    exact anaSqrt (anaDot hw hw) (dot_ne hn)

lemma radial_pos (hn : (Support.radial o d).field x ≠ 0) (z : ℝ) :
    0 < (Support.radial o d).dist z x := sqrt_pos.mpr (dot_pos hn)

lemma grad_plane (d : Point) (z : ℝ) (x : Point) :
    gradient ((Support.plane d).dist z) x = d := by
  have hi : AnalyticAt ℝ (fun y : Point => y) x := analyticAt_id
  have hd : AnalyticAt ℝ (fun _ : Point => d) x := analyticAt_const
  have hz : AnalyticAt ℝ (fun _ : Point => z) x := analyticAt_const
  apply dotProduct_eq
  intro u
  have h := anaAdd (anaDot hd hi) hz
  change gradient (fun y => d ⬝ᵥ y + z) x ⬝ᵥ u = _
  rw [← D_grad u h,D_add u (anaDot hd hi) hz,D_dot u hd hi,D_id,
    D_const,D_const,zero_dotProduct,zero_add,add_zero]

lemma grad_radial (hd : AxisDir d) (hn : (Support.radial o d).field x ≠ 0) (z : ℝ) :
    gradient ((Support.radial o d).dist z) x = normalize ((Support.radial o d).field x) := by
  let T := (Support.radial o d).field
  have ht : AnalyticAt ℝ T x := (Support.radial o d).analytic x
  have he (u : Point) : D u T x = proj d u := deriv_radial o d u x
  have hp : proj d (T x) = T x := proj_self hd (x-o)
  apply dotProduct_eq
  intro u
  have hs := anaSqrt (anaDot ht ht) (dot_ne hn)
  change gradient (fun y => √(T y ⬝ᵥ T y)) x ⬝ᵥ u = normalize (T x) ⬝ᵥ u
  rw [← D_grad u hs,D_sqrt u (anaDot ht ht) (dot_ne hn),D_dot u ht ht,he,
    dotProduct_comm (proj d u),← proj_dot,hp,normalize,smul_dotProduct,smul_eq_mul]
  ring

lemma unit_grad (hv : A.Valid) (hn : A.field x ≠ 0) (z : ℝ) :
    gradient (A.dist z) x ⬝ᵥ gradient (A.dist z) x = 1 := by
  cases A with
  | plane d => rw [grad_plane]; exact hv
  | radial o d => rw [grad_radial hv hn]; exact unit_normalize hn

lemma grad_ne (hv : A.Valid) (hn : A.field x ≠ 0) (z : ℝ) : gradient (A.dist z) x ≠ 0 := by
  intro h
  have hh := unit_grad hv hn z
  simp [h] at hh

lemma aligns_dist (hv : A.Valid) (hn : A.field x ≠ 0) (z : ℝ) :
    A.aligns (A.dist z) x := by
  cases A with
  | plane d => rw [aligns,grad_plane]; exact cross_self _
  | radial o d => rw [aligns,grad_radial hv hn,normalize,map_smul,cross_self,smul_zero]

lemma grad_aligned (hv : A.Valid) (hn : A.field x ≠ 0) (ha : A.aligns a x) (z : ℝ) :
    ∃ r : ℝ, gradient a x = r • gradient (A.dist z) x := by
  have hg := aligns_dist hv hn z
  obtain ⟨s,hs⟩ := parallel hg hn
  apply parallel _ (grad_ne hv hn z)
  rw [hs,map_smul,LinearMap.smul_apply,show A.field x ⨯₃ gradient a x = 0 from ha,smul_zero]

lemma radial_div (o d x : Point) :
    divergence (Support.radial o d).field x = 3 - d ⬝ᵥ d := by
  simp only [divergence,deriv_radial,proj,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    dotProduct_comm (axis _) d,dot_axis]
  simp [axis,dot₃]
  ring

lemma radial_lap (hd : AxisDir d) (hn : (Support.radial o d).field x ≠ 0) (z : ℝ) :
    laplacian ((Support.radial o d).dist z) x =
      (2 - d ⬝ᵥ d) / (Support.radial o d).dist z x := by
  let A := Support.radial o d
  let t := A.dist z
  have ht : AnalyticAt ℝ t x := anaDist hn z
  have he : A.field =ᶠ[𝓝 x] fun y => t y • gradient t y := by
    filter_upwards [(A.analytic x).continuousAt.eventually_ne hn] with y hy
    have he' : gradient t y = normalize (A.field y) := grad_radial hd hy z
    rw [he']
    exact (smul_inv_smul₀ (radial_pos hy z).ne' _).symm
  have h₁ := divergence_congr he
  have hu : gradient t x ⬝ᵥ gradient t x = 1 := unit_grad (A := Support.radial o d) hd hn z
  rw [divergence_smul ht (anaGrad ht),hu,divergence_grad ht,
    show divergence A.field x = _ from radial_div o d x] at h₁
  change laplacian t x = (2 - d ⬝ᵥ d) / t x
  rw [eq_div_iff (show t x ≠ 0 from (radial_pos hn z).ne')]
  linarith

theorem lap (hv : A.Valid) (hn : A.field x ≠ 0) (z : ℝ) :
    laplacian (A.dist z) x = A.j / A.dist z x := by
  cases A with
  | plane d =>
    rw [← divergence_grad (anaDist hn z)]
    simp only [divergence,j,zero_div]
    have he : gradient ((Support.plane d).dist z) = (fun _ => d) := funext (grad_plane d z)
    simp [he]
  | radial o d => exact radial_lap hv hn z

end Support

end Heat.Helmholtz
